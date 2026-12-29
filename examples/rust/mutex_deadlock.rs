use std::sync::Mutex;
use std::thread;

static A: Mutex<()> = Mutex::new(());
static B: Mutex<()> = Mutex::new(());

fn thread0() {
    let _a = A.lock().unwrap();
    let _b = B.lock().unwrap();
}

fn thread1() {
    let _b = B.lock().unwrap();
    let _a = A.lock().unwrap();
}

fn main() {
    let a = thread::spawn(thread0);
    let b = thread::spawn(thread1);
    let _ = (a, b);
}
