public class store_buffering {
    static volatile long x;
    static volatile long y;

    static void thread0() {
        x = 1;
        long r = y;
    }

    static void thread1() {
        y = 1;
        long r = x;
    }

    public static void main(String[] args) throws Exception {
        Thread a = new Thread(store_buffering::thread0);
        Thread b = new Thread(store_buffering::thread1);
        a.start();
        b.start();
        a.join();
        b.join();
    }
}
