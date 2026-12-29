public class mutex_deadlock {
    static final Object a = new Object();
    static final Object b = new Object();

    static void thread0() {
        synchronized (a) {
            synchronized (b) {
            }
        }
    }

    static void thread1() {
        synchronized (b) {
            synchronized (a) {
            }
        }
    }

    public static void main(String[] args) throws Exception {
        Thread t0 = new Thread(mutex_deadlock::thread0);
        Thread t1 = new Thread(mutex_deadlock::thread1);
        t0.start();
        t1.start();
        t0.join();
        t1.join();
    }
}
