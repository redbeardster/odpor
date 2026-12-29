public class racy_increment {
    static volatile long x;

    static void thread0() {
        long r = x;
        x = r + 1;
    }

    static void thread1() {
        long r = x;
        x = r + 1;
    }

    public static void main(String[] args) throws Exception {
        Thread a = new Thread(racy_increment::thread0);
        Thread b = new Thread(racy_increment::thread1);
        a.start();
        b.start();
        a.join();
        b.join();
    }
}
