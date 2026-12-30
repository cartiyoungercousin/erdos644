// Dense dual simplex for the cover search: max x0 (= t, <= 165), rows a.x + k >= 0, x >= 0.
// Rows and columns are added and removed in stack order; a solve starts from the deepest saved optimal dictionary.
// Nothing here is trusted: every closure is re-proved from the returned dual vector in exact arithmetic.
#include <vector>
#include <cmath>
#include <cstring>
#include <cstdlib>
#include <algorithm>
using std::vector;
static const int CAP = -2000000000;   // slack of t<=165
static const int TLO = -1999999999;   // temporary row t>=t0 (minimisation only)

struct Dict {
    int m = 0, n = 0, W = 8, nrows = 0, ncols = 0;
    vector<double> D;              // (m+1) x W ; row m = objective ; column 0 = constant
    vector<int> bas, non;          // ids: column c >= 0 ; slack of row i = -(i+1)
    double *row(int i) { return D.data() + (size_t)i * W; }
    void widen(int nn) {
        int w = (nn + 1 + 7) & ~7;
        if (w <= W) return;
        w = w + 16;
        vector<double> E((size_t)(m + 1) * w, 0.0);
        for (int i = 0; i <= m; i++) memcpy(E.data() + (size_t)i * w, row(i), sizeof(double) * (n + 1));
        D.swap(E); W = w;
    }
    void addcol(int c) { widen(n + 1); non.push_back(c); n++; for (int i = 0; i <= m; i++) row(i)[n] = 0.0; }
    // append the dictionary row of k + sum a*x (returns its values in out, length n+1)
    void express(int nz, const int *cols, const double *vals, double k, vector<double> &out, vector<int> &pos) {
        out.assign(W, 0.0); out[0] = k;
        int mx = ncols;
        pos.assign(mx, 0);
        for (int j = 0; j < n; j++) if (non[j] >= 0) pos[non[j]] = j + 1;
        for (int i = 0; i < m; i++) if (bas[i] >= 0) pos[bas[i]] = -(i + 1);
        for (int q = 0; q < nz; q++) {
            int p = pos[cols[q]];
            if (p > 0) out[p] += vals[q];
            else { const double *r = row(-p - 1); double a = vals[q]; for (int j = 0; j <= n; j++) out[j] += a * r[j]; }
        }
    }
    void addrow(const vector<double> &v, int id) {
        D.resize((size_t)(m + 2) * W);
        memcpy(row(m + 1), row(m), sizeof(double) * W);   // move objective down
        memcpy(row(m), v.data(), sizeof(double) * W);
        bas.push_back(id); m++;
    }
    __attribute__((target("avx2,fma"))) void pivot(int r, int q) {
        double *pr = row(r); int w = (n + 1 + 3) & ~3;
        double p = pr[q + 1], inv = -1.0 / p;
        for (int j = 0; j <= n; j++) pr[j] *= inv;
        pr[q + 1] = 1.0 / p;
        for (int i = 0; i <= m; i++) {
            if (i == r) continue;
            double *ri = row(i); double f = ri[q + 1];
            if (f == 0.0) continue;
            ri[q + 1] = 0.0;
            #pragma GCC ivdep
            for (int j = 0; j < w; j++) ri[j] += f * pr[j];
        }
        std::swap(bas[r], non[q]);
    }
};

struct LP {
    int ncols = 0;
    vector<vector<int>> rc; vector<vector<double>> rv; vector<double> rk;
    vector<Dict> st; int depth = 0;       // saved optimal dictionaries st[0..depth]
    Dict work, work2;
    vector<double> tmp; vector<int> pos;
    int rule = 1; long iters = 0, solves = 0;
};

static void copydict(Dict &to, const Dict &a) {
    to.m = a.m; to.n = a.n; to.W = a.W; to.nrows = a.nrows; to.ncols = a.ncols;
    to.D.assign(a.D.begin(), a.D.begin() + (size_t)(a.m + 1) * a.W);
    to.bas = a.bas; to.non = a.non;
}
static void sync(LP &L, Dict &d) {       // add the columns and rows not yet in d
    while (d.ncols < L.ncols) { d.addcol(d.ncols); d.ncols++; }
    while (d.nrows < (int)L.rk.size()) {
        int i = d.nrows;
        d.express((int)L.rc[i].size(), L.rc[i].data(), L.rv[i].data(), L.rk[i], L.tmp, L.pos);
        d.addrow(L.tmp, -(i + 1)); d.nrows++;
    }
}
// 0 optimal, 1 infeasible (leaving row in *bad), 2 objective below stop, 3 iteration limit
__attribute__((target("avx2,fma"))) static int dual(LP &L, Dict &d, double stop, int *bad) {
    int limit = 20 * (d.m + d.n) + 200;
    for (int it = 0; it < limit; it++) {
        if (d.row(d.m)[0] < stop) return 2;
        int r = -1; double best = 0;
        bool bland = it > limit / 2;
        for (int i = 0; i < d.m; i++) {
            const double *ri = d.row(i);
            if (ri[0] >= -1e-9) continue;
            if (bland) { r = i; break; }
            double s = ri[0] * ri[0];
            if (L.rule) { double nr = 1.0; int w = (d.n + 1 + 3) & ~3;
                #pragma GCC ivdep
                for (int j = 0; j < w; j++) nr += ri[j] * ri[j];
                s /= (nr - ri[0] * ri[0]); }
            if (s > best) { best = s; r = i; }
        }
        if (r < 0) return 0;
        const double *pr = d.row(r), *ob = d.row(d.m);
        double th = 1e300;
        for (int j = 1; j <= d.n; j++) if (pr[j] > 1e-9) { double t = (std::max(-ob[j], 0.0) + 1e-9) / pr[j]; if (t < th) th = t; }
        if (th == 1e300) { *bad = r; return 1; }
        int q = -1; double big = 0;
        for (int j = 1; j <= d.n; j++) if (pr[j] > 1e-9 && std::max(-ob[j], 0.0) / pr[j] <= th && pr[j] > big) { big = pr[j]; q = j - 1; }
        d.pivot(r, q); L.iters++;
    }
    return 3;
}
static int primal(LP &L, Dict &d) {      // 0 optimal, 3 limit/unbounded
    int limit = 20 * (d.m + d.n) + 200;
    for (int it = 0; it < limit; it++) {
        const double *ob = d.row(d.m); int q = -1; double best = 1e-9;
        bool bland = it > limit / 2;
        for (int j = 1; j <= d.n; j++) if (ob[j] > best) { q = j - 1; if (bland) break; best = ob[j]; }
        if (q < 0) return 0;
        double th = 1e300;
        for (int i = 0; i < d.m; i++) { double a = d.row(i)[q + 1]; if (a < -1e-9) { double t = (std::max(d.row(i)[0], 0.0) + 1e-9) / -a; if (t < th) th = t; } }
        if (th == 1e300) return 3;
        int r = -1; double big = 0;
        for (int i = 0; i < d.m; i++) { double a = d.row(i)[q + 1]; if (a < -1e-9 && std::max(d.row(i)[0], 0.0) / -a <= th && -a > big) { big = -a; r = i; } }
        d.pivot(r, q); L.iters++;
    }
    return 3;
}
static void duals(LP &L, Dict &d, int status, int bad, double *y) {
    int R = (int)L.rk.size();
    for (int i = 0; i < R; i++) y[i] = 0.0;
    const double *src = (status == 1) ? d.row(bad) : d.row(d.m);
    for (int j = 0; j < d.n; j++) { int id = d.non[j]; if (id < 0 && id > TLO - 1 + 2 && id >= -R) { double v = -src[j + 1]; if (v > 0) y[-id - 1] = v; } }
    if (status == 1) { int id = d.bas[bad]; if (id < 0 && id >= -R) y[-id - 1] = 1.0; }
}

extern "C" {
LP *lp_new(int rule) {
    LP *L = new LP(); L->rule = rule; L->st.resize(1);
    Dict &d = L->st[0];
    d.W = 8; d.n = 1; d.m = 1; d.ncols = 1; d.nrows = 0;
    d.D.assign(2 * d.W, 0.0);
    d.row(0)[0] = 165; d.row(0)[1] = -1; d.row(1)[0] = 165; d.row(1)[1] = -1;
    d.bas = {0}; d.non = {CAP};
    L->ncols = 1;
    return L;
}
void lp_free(LP *L) { delete L; }
void lp_col(LP *L) { L->ncols++; }
void lp_row(LP *L, int nz, const int *cols, const double *vals, double k) {
    L->rc.emplace_back(cols, cols + nz); L->rv.emplace_back(vals, vals + nz); L->rk.push_back(k);
}
void lp_trunc(LP *L, int nr, int nc) {
    if ((int)L->rk.size() > nr) { L->rc.resize(nr); L->rv.resize(nr); L->rk.resize(nr); }
    if (L->ncols > nc) L->ncols = nc;
    while (L->depth > 0 && (L->st[L->depth].nrows > nr || L->st[L->depth].ncols > nc)) L->depth--;
}
// status 0 optimal, 1 infeasible, 2 below stop, 3 failed. x[ncols], y[nrows]
int lp_solve(LP *L, double stop, double *obj, double *x, double *y) {
    L->solves++;
    Dict &base = L->st[L->depth];
    copydict(L->work, base); sync(*L, L->work);
    int bad = -1; int s = dual(*L, L->work, stop, &bad);
    Dict &d = L->work;
    *obj = d.row(d.m)[0];
    if (s == 3) return 3;
    duals(*L, d, s, bad, y);
    if (s == 0) {
        for (int c = 0; c < L->ncols; c++) x[c] = 0.0;
        for (int i = 0; i < d.m; i++) if (d.bas[i] >= 0) x[d.bas[i]] = d.row(i)[0];
        if (d.nrows > base.nrows || d.ncols > base.ncols) {
            if ((int)L->st.size() <= L->depth + 1) L->st.resize(L->depth + 2);
            copydict(L->st[++L->depth], d);
        }
    }
    return s;
}
// minimise sum ev*x + k0 over the rows with t >= t0. status 0 ok, 1 infeasible, 3 failed
int lp_min(LP *L, int nz, const int *ec, const double *ev, double t0, double *val, double *y) {
    copydict(L->work2, L->st[L->depth]); Dict &d = L->work2; sync(*L, d);
    int tc = 0; double one = 1.0;
    d.express(1, &tc, &one, -t0, L->tmp, L->pos); d.addrow(L->tmp, TLO);
    int bad = -1; int s = dual(*L, d, -1e300, &bad);
    if (s == 3) return 3;
    if (s == 1) { duals(*L, d, 1, bad, y); return 1; }
    vector<double> ne(nz); for (int i = 0; i < nz; i++) ne[i] = -ev[i];
    d.express(nz, ec, ne.data(), 0.0, L->tmp, L->pos);
    memcpy(d.row(d.m), L->tmp.data(), sizeof(double) * d.W);
    if (primal(*L, d)) return 3;
    *val = -d.row(d.m)[0];
    duals(*L, d, 0, -1, y);
    return 0;
}
void lp_stats(LP *L, long *out) { out[0] = L->solves; out[1] = L->iters; }
}
