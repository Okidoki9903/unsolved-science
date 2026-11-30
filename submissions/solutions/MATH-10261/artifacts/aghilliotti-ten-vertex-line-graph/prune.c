#include "nauty.h"

/* Reject exactly when a vertex neighbourhood contains a cycle. */
int cyclic_neighbourhood(graph *g, int n, int maxn)
{
    (void)maxn;
    for (int v = 0; v < n; v++) {
        setword remaining = g[v];
        while (remaining) {
            setword pending = remaining;
            int peeled = 0;
            while (pending) {
                int x = FIRSTBIT(pending);
                DELELEMENT(&pending, x);
                if (POPCOUNT(g[x] & remaining) < 2) {
                    DELELEMENT(&remaining, x);
                    peeled = 1;
                    break;
                }
            }
            if (!peeled)
                return 1;
        }
    }
    return 0;
}
