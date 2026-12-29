#include <pthread.h>

pthread_mutex_t a;
pthread_mutex_t b;

void *thread0(void *arg) {
    pthread_mutex_lock(&a);
    pthread_mutex_lock(&b);
    pthread_mutex_unlock(&b);
    pthread_mutex_unlock(&a);
    return 0;
}

void *thread1(void *arg) {
    pthread_mutex_lock(&b);
    pthread_mutex_lock(&a);
    pthread_mutex_unlock(&a);
    pthread_mutex_unlock(&b);
    return 0;
}

int main(void) {
    pthread_t x, y;
    pthread_create(&x, 0, thread0, 0);
    pthread_create(&y, 0, thread1, 0);
    pthread_join(x, 0);
    pthread_join(y, 0);
    return 0;
}
