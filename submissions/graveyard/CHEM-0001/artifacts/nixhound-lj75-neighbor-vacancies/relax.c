/* Unconstrained L-BFGS quench for a 75-atom, untruncated LJ cluster. */
#include <math.h>
#include <string.h>

enum { atoms = 75, dims = 225, memory = 10 };

static double dot(const double *x, const double *y) {
    double sum = 0.0;
    for (int k = 0; k < dims; k++) sum += x[k] * y[k];
    return sum;
}

static double max_abs(const double *x) {
    double largest = 0.0;
    for (int k = 0; k < dims; k++) largest = fmax(largest, fabs(x[k]));
    return largest;
}

static double evaluate(const double *x, double *g) {
    long double energy = 0.0L;
    memset(g, 0, dims * sizeof(double));
    for (int i = 0; i < dims; i += 3) {
        for (int j = 0; j < i; j += 3) {
            double dx = x[i] - x[j], dy = x[i+1] - x[j+1], dz = x[i+2] - x[j+2];
            double d2 = dx*dx + dy*dy + dz*dz;
            if (d2 < 1e-10) return INFINITY;
            double inv = 1.0 / d2, u = inv*inv*inv;
            energy += 4.0 * u * (u - 1.0);
            double c = 24 * inv * u * (1 - 2*u);
            g[i] += c*dx; g[j] -= c*dx;
            g[i+1] += c*dy; g[j+1] -= c*dy;
            g[i+2] += c*dz; g[j+2] -= c*dz;
        }
    }
    return (double)energy;
}

/* Return iterations, or negative status on stalling or hitting the iteration cap. */
int relax(double *x, double *energy, double *residual) {
    double g[dims], next_g[dims], next_x[dims], step[dims];
    double s[memory][dims], y[memory][dims], rho[memory], alpha[memory];
    double scale = 0.01;
    int count = 0, next = 0, iter;
    *energy = evaluate(x, g);
    for (iter = 0; iter < 1200; iter++) {
        *residual = max_abs(g);
        if (*residual < 1e-6) return iter;
        memcpy(step, g, sizeof(step));
        for (int t = 0; t < count; t++) {
            int idx = (next + memory - 1 - t) % memory;
            alpha[idx] = rho[idx] * dot(s[idx], step);
            for (int k = 0; k < dims; k++) step[k] -= alpha[idx] * y[idx][k];
        }
        for (int k = 0; k < dims; k++) step[k] *= scale;
        for (int t = count; t > 0; t--) {
            int idx = (next + memory - t) % memory;
            double beta = rho[idx] * dot(y[idx], step);
            for (int k = 0; k < dims; k++) step[k] += s[idx][k] * (alpha[idx] - beta);
        }
        for (int k = 0; k < dims; k++) step[k] = -step[k];
        double slope = dot(g, step);
        if (!(slope < 0)) {
            count = 0;
            for (int k = 0; k < dims; k++) step[k] = -0.01 * g[k];
            slope = dot(g,step);
        }
        double a = fmin(1.0, 0.3 / max_abs(step)), trial = INFINITY;
        int line;
        for (line = 0; line < 40; line++, a *= 0.5) {
            for (int k = 0; k < dims; k++) next_x[k] = x[k] + a*step[k];
            trial = evaluate(next_x, next_g);
            if (trial <= *energy + 1e-4 * a * slope) break;
        }
        if (line == 40) return -1;
        double curvature = 0, norm_change = 0;
        for (int k = 0; k < dims; k++) {
            double dg = next_g[k] - g[k], dx = next_x[k] - x[k];
            curvature += dx * dg;
            norm_change += dg * dg;
        }
        if (curvature > 1e-24 && norm_change > 0) {
            for (int k = 0; k < dims; k++) {
                s[next][k] = next_x[k] - x[k];
                y[next][k] = next_g[k] - g[k];
            }
            rho[next] = 1.0 / curvature;
            scale = curvature / norm_change;
            next = (next + 1) % memory;
            if (count < memory) count++;
        }
        memcpy(x, next_x, sizeof(next_x));
        memcpy(g, next_g, sizeof(next_g));
        *energy = trial;
    }
    *residual = max_abs(g);
    return -2;
}
