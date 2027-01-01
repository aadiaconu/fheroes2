#define _GNU_SOURCE
#include <time.h>
#include <dlfcn.h>
#include <stdint.h>
#include <pthread.h>
// Virtual clock: sleeping only moves the clock forward.
static _Atomic int64_t shift; static pthread_t mainT; static int init;
__attribute__((constructor)) static void c(void){mainT=pthread_self();init=1;}
int clock_gettime(clockid_t id, struct timespec*t){static int(*r)(clockid_t,struct timespec*);if(!r)r=dlsym(RTLD_NEXT,"clock_gettime");int q=r(id,t);if(id!=CLOCK_MONOTONIC&&id!=CLOCK_MONOTONIC_RAW)return q;if(init&&pthread_equal(pthread_self(),mainT))shift+=50000;int64_t n=t->tv_sec*1000000000LL+t->tv_nsec+shift;t->tv_sec=n/1000000000;t->tv_nsec=n%1000000000;return q;}
int nanosleep(const struct timespec*a,struct timespec*b){static int(*r)(const struct timespec*,struct timespec*);if(!r)r=dlsym(RTLD_NEXT,"nanosleep");if(init&&pthread_equal(pthread_self(),mainT)){shift+=a->tv_sec*1000000000LL+a->tv_nsec;return 0;}return r(a,b);}
int clock_nanosleep(clockid_t i,int f,const struct timespec*a,struct timespec*b){if(!f)return nanosleep(a,b)?-1:0;return 0;}
