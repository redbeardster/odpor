public class jz_branch {
    static volatile long x;

    static void thread0() {
        long r = x;
        if (r == 0) {
            x = 1;
        } else {
            x = 2;
        }
    }

    public static void main(String[] args) throws Exception {
        Thread a = new Thread(jz_branch::thread0);
        a.start();
        a.join();
    }
}
