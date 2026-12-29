use std::sync::atomic::{AtomicI64, Ordering};
use std::thread;

static X: AtomicI64 = AtomicI64::new(0);

fn thread0() {
    let r = X.load(Ordering::SeqCst);
    X.store(r + 1, Ordering::SeqCst);
}

fn thread1() {
    let r = X.load(Ordering::SeqCst);
    X.store(r + 1, Ordering::SeqCst);
}

fn main() {
    let a = thread::spawn(thread0);
    let b = thread::spawn(thread1);
    a.join().unwrap();
    b.join().unwrap();
}
