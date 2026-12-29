#include <pthread.h>

long x;

void *thread0(void *arg) {
    long r = x;
    if (r == 0) {
        x = 1;
    } else {
        x = 2;
    }
    return 0;
}

int main(void) {
    pthread_t a;
    pthread_create(&a, 0, thread0, 0);
    pthread_join(a, 0);
    return 0;
}
