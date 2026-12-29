public class mutex_increment {
    static volatile long x;
    static final Object m = new Object();

    static void thread0() {
        synchronized (m) {
            long r = x;
            x = r + 1;
        }
    }

    static void thread1() {
        synchronized (m) {
            long r = x;
            x = r + 1;
        }
    }

    public static void main(String[] args) throws Exception {
        Thread a = new Thread(mutex_increment::thread0);
        Thread b = new Thread(mutex_increment::thread1);
        a.start();
        b.start();
        a.join();
        b.join();
    }
}
