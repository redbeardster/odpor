#include <pthread.h>

long x;

void *thread0(void *arg) {
    x = 1;
    long r = x;
    (void)r;
    return 0;
}

int main(void) {
    pthread_t a;
    pthread_create(&a, 0, thread0, 0);
    pthread_join(a, 0);
    return 0;
}
