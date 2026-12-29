import java.util.concurrent.atomic.AtomicLong;

public class spinlock {
    static final AtomicLong lock = new AtomicLong(0);
    static volatile long x;

    static void thread0() {
        while (!lock.compareAndSet(0, 1)) {
        }
        long r = x;
        x = r + 1;
        lock.set(0);
    }

    static void thread1() {
        while (!lock.compareAndSet(0, 1)) {
        }
        long r = x;
        x = r + 1;
        lock.set(0);
    }

    public static void main(String[] args) throws Exception {
        Thread a = new Thread(spinlock::thread0);
        Thread b = new Thread(spinlock::thread1);
        a.start();
        b.start();
        a.join();
        b.join();
    }
}
