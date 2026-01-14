#include <atomic>
#include <chrono>
#include <condition_variable>
#include <deque>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>
#include <algorithm> // clamp, min, max

// ncurses
#include <ncurses.h>

using namespace std::chrono_literals;

enum class State
{
    Thinking,
    Hungry,
    Eating
};

static const char *to_string(State s)
{
    switch (s)
    {
    case State::Thinking:
        return "THINKING";
    case State::Hungry:
        return "HUNGRY";
    case State::Eating:
        return "EATING";
    }
    return "????";
}

struct Snapshot
{
    std::vector<State> states;
    std::vector<int> fork_owner; // -1 = wolny, inaczej id filozofa
    std::deque<int> hungry_queue;
    std::vector<int> eat_count;
    std::vector<bool> granted;

    // NOWE: progress 0..100 dla aktualnej czynności (thinking/eating)
    std::vector<int> progress;
};

class Table
{
public:
    explicit Table(int n)
        : n_(n),
          fork_owner_(n, -1),
          states_(n, State::Thinking),
          in_queue_(n, false),
          granted_(n, false),
          eat_count_(n, 0),
          progress_(n, 0) {}

    // NOWE: aktualizacja progressu (0..100)
    void set_progress(int id, int percent)
    {
        percent = std::clamp(percent, 0, 100);
        std::lock_guard<std::mutex> lock(m_);
        progress_[id] = percent;
    }

    // Filozof prosi o jedzenie i czeka aż dostanie "granted"
    void request_to_eat(int id)
    {
        std::unique_lock<std::mutex> lock(m_);

        states_[id] = State::Hungry;
        progress_[id] = 0; // ważne: w hungry nie pokazujemy starego 100%

        if (!in_queue_[id])
        {
            hungry_queue_.push_back(id);
            in_queue_[id] = true;
        }

        schedule_nolock();
        cv_.notify_all(); // ktoś mógł dostać granted

        cv_.wait(lock, [&]
                 { return granted_[id]; });

        // Mamy pozwolenie i trzymamy lock -> zajmujemy widelce atomowo
        fork_owner_[left_fork(id)] = id;
        fork_owner_[right_fork(id)] = id;

        granted_[id] = false; // zużyliśmy pozwolenie
        states_[id] = State::Eating;
        // progress zostanie “od 0 do 100” robiony w Philosopher::eat()
    }

    void finish_eating(int id)
    {
        std::lock_guard<std::mutex> lock(m_);

        fork_owner_[left_fork(id)] = -1;
        fork_owner_[right_fork(id)] = -1;

        remove_from_queue_nolock(id);

        eat_count_[id] += 1;
        states_[id] = State::Thinking;
        // NIE zeruję progressu tutaj — zostaje 100% po jedzeniu,
        // a na starcie myślenia i tak ustawimy 0% (i będzie ładny “pełny pasek” przez chwilę)

        schedule_nolock();
        cv_.notify_all();
    }

    void cleanup_on_exit(int id)
    {
        std::lock_guard<std::mutex> lock(m_);
        remove_from_queue_nolock(id);
        granted_[id] = false;
        states_[id] = State::Thinking;
        progress_[id] = 100; // “zakończony” wątek wygląda jak pełny THINKING

        schedule_nolock();
        cv_.notify_all();
    }

    Snapshot snapshot() const
    {
        std::lock_guard<std::mutex> lock(m_);
        return Snapshot{states_, fork_owner_, hungry_queue_, eat_count_, granted_, progress_};
    }

private:
    int n_;
    mutable std::mutex m_;
    std::condition_variable cv_;

    std::vector<int> fork_owner_;
    std::vector<State> states_;
    std::deque<int> hungry_queue_;
    std::vector<bool> in_queue_;
    std::vector<bool> granted_;
    std::vector<int> eat_count_;

    std::vector<int> progress_; // NOWE

    int left_fork(int id) const { return id; }
    int right_fork(int id) const { return (id + 1) % n_; }

    void remove_from_queue_nolock(int id)
    {
        if (!in_queue_[id])
            return;
        for (auto it = hungry_queue_.begin(); it != hungry_queue_.end(); ++it)
        {
            if (*it == id)
            {
                hungry_queue_.erase(it);
                in_queue_[id] = false;
                return;
            }
        }
        in_queue_[id] = false;
    }

    // Fair + większa równoległość
    // Fair + większa równoległość (wariant B):
    // Chronimy TYLKO filozofa z przodu kolejki (najstarszego głodnego).
    // Inni mogą dostać granted, o ile nie zabierają mu aktualnie wolnych widelców
    // i nie kolidują z rezerwacjami w tym przebiegu (reserved_fork).
    void schedule_nolock()
    {
        std::vector<bool> reserved_fork(n_, false);

        if (hungry_queue_.empty())
            return;

        const int head = hungry_queue_.front();
        const int head_lf = left_fork(head);
        const int head_rf = right_fork(head);

        // Czy dany filozof próbuje użyć widelca, który aktualnie powinien być "zarezerwowany"
        // dla heada (bo jest wolny i head go potrzebuje)?
        auto steals_free_fork_from_head = [&](int id, int lf, int rf) -> bool
        {
            if (id == head)
                return false;

            // Chronimy tylko TE widelce heada, które są w tej chwili wolne.
            // Jeśli któryś jest zajęty (fork_owner != -1), to i tak nikt inny go nie weźmie.
            if (fork_owner_[head_lf] == -1 && (lf == head_lf || rf == head_lf))
                return true;
            if (fork_owner_[head_rf] == -1 && (lf == head_rf || rf == head_rf))
                return true;

            return false;
        };

        for (int id : hungry_queue_)
        {
            int lf = left_fork(id);
            int rf = right_fork(id);

            if (!granted_[id])
            {
                bool forks_free = (fork_owner_[lf] == -1 && fork_owner_[rf] == -1);
                bool conflicts_with_this_pass = reserved_fork[lf] || reserved_fork[rf];
                bool steals_from_head = steals_free_fork_from_head(id, lf, rf);

                if (forks_free && !conflicts_with_this_pass && !steals_from_head)
                {
                    granted_[id] = true;
                    reserved_fork[lf] = true;
                    reserved_fork[rf] = true;
                }
            }
            else
            {
                // Ktoś ma już granted (czeka, aż się obudzi i zabierze widelce),
                // więc traktujemy jego widelce jako zarezerwowane w tym przebiegu.
                reserved_fork[lf] = true;
                reserved_fork[rf] = true;
            }
        }
    }
};

class Philosopher
{
public:
    Philosopher(int id, Table &table, int meals_target, std::atomic<int> &finished_count)
        : id_(id),
          table_(table),
          meals_target_(meals_target),
          finished_count_(finished_count),
          rng_(std::random_device{}()),
          think_ms_(3000, 8000),
          eat_ms_(3000, 8000) {}

    void operator()()
    {
        for (int eaten = 0; eaten < meals_target_; ++eaten)
        {
            think(); // progress 0..100
            table_.request_to_eat(id_);
            eat(); // progress 0..100
            table_.finish_eating(id_);
        }

        table_.cleanup_on_exit(id_);
        finished_count_.fetch_add(1);
    }

private:
    int id_;
    Table &table_;
    int meals_target_;
    std::atomic<int> &finished_count_;

    std::mt19937 rng_;
    std::uniform_int_distribution<int> think_ms_;
    std::uniform_int_distribution<int> eat_ms_;

    void run_phase_with_progress(int total_ms)
    {
        const int step_ms = 50; // “płynność” paska
        int elapsed = 0;

        table_.set_progress(id_, 0);

        while (elapsed < total_ms)
        {
            int chunk = std::min(step_ms, total_ms - elapsed);
            std::this_thread::sleep_for(std::chrono::milliseconds(chunk));
            elapsed += chunk;

            int pct = (elapsed * 100) / total_ms;
            table_.set_progress(id_, pct);
        }

        table_.set_progress(id_, 100);
    }

    void think()
    {
        int total = think_ms_(rng_);
        run_phase_with_progress(total);
    }

    void eat()
    {
        int total = eat_ms_(rng_);
        run_phase_with_progress(total);
    }
};

// RAII dla ncurses
struct NcursesSession
{
    NcursesSession()
    {
        initscr();
        cbreak();
        noecho();
        curs_set(0);
        keypad(stdscr, TRUE);
        nodelay(stdscr, TRUE);

        if (has_colors())
        {
            start_color();
            use_default_colors();
            init_pair(1, COLOR_GREEN, -1);   // EATING
            init_pair(2, COLOR_YELLOW, -1);  // HUNGRY
            init_pair(3, COLOR_CYAN, -1);    // THINKING
            init_pair(4, COLOR_MAGENTA, -1); // Fork occupied
        }
    }
    ~NcursesSession() { endwin(); }
};

static int color_for_state(State s)
{
    switch (s)
    {
    case State::Eating:
        return 1;
    case State::Hungry:
        return 2;
    case State::Thinking:
        return 3;
    }
    return 3;
}

static std::string make_bar(int width, int percent)
{
    width = std::max(3, width);
    percent = std::clamp(percent, 0, 100);
    int filled = (width * percent) / 100;
    return "[" + std::string(filled, '#') + std::string(width - filled, ' ') + "]";
}

static void render_loop(Table &table, const std::atomic<int> &finished_count, int N, int fps)
{
    NcursesSession session;
    const auto frame = std::chrono::milliseconds(1000 / std::max(1, fps));

    while (true)
    {
        auto s = table.snapshot();
        int finished = finished_count.load();
        if (finished >= N)
            break;

        erase();

        int row = 0;
        mvprintw(row++, 0, "Dining Philosophers | Finished: %d/%d", finished, N);
        mvprintw(row++, 0, "Progress bars fill during THINKING/EATING (Hungry = waiting).");
        row++;

        // Forks (opcjonalnie zostawiłem, bo fajnie pokazuje równoległość)
        mvprintw(row++, 0, "Forks (index:owner, - = free):");
        int col = 0;
        for (int i = 0; i < (int)s.fork_owner.size(); ++i)
        {
            int owner = s.fork_owner[i];
            if (owner == -1)
            {
                mvprintw(row, col, "[%d:-] ", i);
            }
            else
            {
                if (has_colors())
                    attron(COLOR_PAIR(4));
                mvprintw(row, col, "[%d:%d] ", i, owner);
                if (has_colors())
                    attroff(COLOR_PAIR(4));
            }
            col += 7;
            if (col > COLS - 8)
            {
                row++;
                col = 0;
            }
        }
        row += 2;

        row++; // mały odstęp po widelcach

        // Kolejka głodnych (FIFO)
        mvprintw(row++, 0, "Hungry queue (FIFO): ");
        int qcol = 22;
        if (s.hungry_queue.empty())
        {
            mvprintw(row - 1, qcol, "(empty)");
        }
        else
        {
            for (int id : s.hungry_queue)
            {
                mvprintw(row - 1, qcol, "%d ", id);
                qcol += 2;
                if (qcol > COLS - 3)
                    break;
            }
        }

        row++; // odstęp przed tabelą filozofów

        // Tabela filozofów z progress barami
        int bar_width = std::min(40, std::max(10, COLS - 45)); // dopasuj do okna
        mvprintw(row++, 0, "ID | STATE     | PROGRESS%s| eaten | forks(L,R) | granted",
                 (bar_width < 10 ? "" : std::string(bar_width - 8, ' ').c_str()));
        mvprintw(row++, 0, "---+-----------+-----------------------------------------------");

        int n = (int)s.states.size();
        for (int i = 0; i < n; ++i)
        {
            State st = s.states[i];
            int lf = i;
            int rf = (i + 1) % n;

            int pct = s.progress[i];
            if (st == State::Hungry)
                pct = 0; // czekanie = pusty pasek (czytelniej)

            std::string bar = make_bar(bar_width, pct);

            if (has_colors())
                attron(COLOR_PAIR(color_for_state(st)));

            mvprintw(row, 0, "%2d | %-9s | %s %3d%% | %5d | (%2d,%2d) |   %c",
                     i, to_string(st), bar.c_str(), pct, s.eat_count[i],
                     s.fork_owner[lf], s.fork_owner[rf],
                     s.granted[i] ? 'T' : 'F');

            if (has_colors())
                attroff(COLOR_PAIR(color_for_state(st)));

            row++;

            if (row >= LINES - 2)
            {
                mvprintw(row, 0, "... window too small ...");
                break;
            }
        }

        mvprintw(LINES - 1, 0, "Rendering at ~%d FPS. Press Ctrl+C to exit.", fps);
        refresh();

        std::this_thread::sleep_for(frame);
    }
}

int main(int argc, char **argv)
{
    if (argc < 2)
    {
        fprintf(stderr, "Usage: %s N [meals_per_philosopher]\n", argv[0]);
        return 1;
    }

    int N = 0;
    int meals_target = 10;

    try
    {
        N = std::stoi(argv[1]);
        if (argc >= 3)
            meals_target = std::stoi(argv[2]);
    }
    catch (...)
    {
        fprintf(stderr, "Invalid arguments.\n");
        return 1;
    }

    if (N < 5)
    {
        fprintf(stderr, "N must be >= 5.\n");
        return 1;
    }
    if (meals_target < 1)
    {
        fprintf(stderr, "meals_per_philosopher must be >= 1.\n");
        return 1;
    }

    Table table(N);
    std::atomic<int> finished_count{0};

    std::vector<std::thread> threads;
    threads.reserve(N);

    for (int i = 0; i < N; ++i)
    {
        Philosopher p(i, table, meals_target, finished_count);
        threads.emplace_back([p]() mutable
                             { p(); });
    }

    std::thread renderer([&]
                         { render_loop(table, finished_count, N, /*fps=*/15); });

    for (auto &t : threads)
        t.join();
    if (renderer.joinable())
        renderer.join();

    return 0;
}
