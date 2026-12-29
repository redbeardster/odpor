#include <pthread.h>

long data;
long flag;

void *thread0(void *arg) {
    data = 1;
    flag = 1;
    return 0;
}

void *thread1(void *arg) {
    long f = flag;
    long d = data;
    (void)f;
    (void)d;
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
