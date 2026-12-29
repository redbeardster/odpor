#include <pthread.h>

long x;
pthread_mutex_t m;

void *thread0(void *arg) {
    pthread_mutex_lock(&m);
    long r = x;
    x = r + 1;
    pthread_mutex_unlock(&m);
    return 0;
}

void *thread1(void *arg) {
    pthread_mutex_lock(&m);
    long r = x;
    x = r + 1;
    pthread_mutex_unlock(&m);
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
