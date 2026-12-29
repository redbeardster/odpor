use std::sync::atomic::{AtomicI64, Ordering};
use std::thread;

static LOCK: AtomicI64 = AtomicI64::new(0);
static X: AtomicI64 = AtomicI64::new(0);

fn thread_body() {
    while LOCK
        .compare_exchange(0, 1, Ordering::SeqCst, Ordering::SeqCst)
        .is_err()
    {}
    let r = X.load(Ordering::SeqCst);
    X.store(r + 1, Ordering::SeqCst);
    LOCK.store(0, Ordering::SeqCst);
}

fn main() {
    let a = thread::spawn(thread_body);
    let b = thread::spawn(thread_body);
    a.join().unwrap();
    b.join().unwrap();
}
