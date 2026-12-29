#include <pthread.h>

long lock;
long x;

void *thread0(void *arg) {
    while (!__sync_bool_compare_and_swap(&lock, 0, 1)) {
    }
    long r = x;
    x = r + 1;
    lock = 0;
    return 0;
}

void *thread1(void *arg) {
    while (!__sync_bool_compare_and_swap(&lock, 0, 1)) {
    }
    long r = x;
    x = r + 1;
    lock = 0;
    return 0;
}

int main(void) {
    pthread_t a, b;
    pthread_create(&a, 0, thread0, 0);
    pthread_create(&b, 0, thread1, 0);
    pthread_join(a, 0);
    pthread_join(b, 0);
    return 0;
}
