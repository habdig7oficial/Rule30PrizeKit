// Forward search: read the center to the right from a given beginning, cell by cell, and drop a branch as soon as a rule breaks.
// Same rules as word_solver.py, levels V..TOP, no period used.  Up to TOP = 8 the needed history fits in 128 bits.
//   c++ -O3 -std=c++17 -pthread forward.cpp -o forward
//   ./forward V TOP BEGINNING SECONDS [wbw] [nomono]      example: ./forward 4 7 11 50
// "a branch goes on" means that one branch reached tick 2000.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <thread>
#include <atomic>
#include <chrono>
#include <algorithm>
using namespace std;
typedef unsigned __int128 H; typedef unsigned long long U;
int v, top; bool wbw, nomono; double sec; H mask[12]; atomic<bool> halt{false}; auto T0 = chrono::steady_clock::now();
double now() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }
int par(H x) { return __builtin_parityll((U)x ^ (U)(x >> 64)); }
// tick t, a = c(t), b = c(t+1); bit j of pairs = two(t-1-j); mono, w1, w2 = sets of levels that ask something of the next ticks
struct State { int t, a, b; H pairs; unsigned mono, w1, w2; };
bool step(State& s) {                              // check tick t, then add it to the history
  unsigned mono = 0, w1 = 0;
  for (int k = v; k <= top; k++) {
    if (s.t < (1 << (k - 1))) continue;            // S_k(t) would need cells before the beginning
    int x = par(s.pairs & mask[k]);
    if (s.a) { if (x == s.b) return false; continue; }                        // black
    if (!nomono && (s.mono >> k & 1) && x == s.b) return false;                // mono
    if (wbw && (s.w2 >> k & 1) && x != s.b) return false;                      // cell 1 black again two ticks later
    if (!s.b && x) mono |= 1u << k;
    if (s.b && !x) w1 |= 1u << k;                  // cell 1 is black here and the center is 0,1
  }
  s.w2 = s.a && !s.b ? s.w1 : 0; s.w1 = w1;        // center 0,1,0
  s.mono = mono; s.pairs = s.pairs << 1 | (H)(s.a & s.b);
  return true;
}
State child(const State& s, int z) { State u = s; u.t++; u.a = s.b; u.b = z; return u; }
struct Result { U steps = 0; int last = 0; bool on = false; };
void search(const State& s, Result& r) {
  if ((++r.steps & 0xfffff) == 0 && now() > sec) halt = true;
  if (halt) return;
  r.last = max(r.last, s.t);
  if (s.t >= 2000) { r.on = true; return; }
  for (int z = 1; z >= 0 && !r.on; z--) { State u = child(s, z); if (step(u)) search(u, r); else r.steps++; }
}
int main(int n, char** w) {
  if (n < 5) { puts("usage: forward V TOP BEGINNING SECONDS [wbw] [nomono]"); return 1; }
  v = atoi(w[1]); top = atoi(w[2]); string p = w[3]; sec = atof(w[4]);
  for (int i = 5; i < n; i++) { wbw |= !strcmp(w[i], "wbw"); nomono |= !strcmp(w[i], "nomono"); }
  if (top > 8 || v < 1 || p.size() < 2) { puts("need 1 <= V, TOP <= 8, BEGINNING of at least 2 cells"); return 1; }
  for (int k = 1; k <= top; k++) for (int i = 0; i < k; i++) mask[k] |= (H)1 << ((1 << i) - 1);
  vector<State> A{{0, p[0] - '0', p[1] - '0', 0, 0, 0, 0}}; U steps = 1; if (!step(A[0])) A.clear();
  for (int d = 0; d < 28; d++) {                   // starting pieces, shared out over the cores
    vector<State> B;
    for (auto& s : A) for (int z = 0; z < 2; z++) {
      if (s.t + 2 < (int)p.size() && p[s.t + 2] - '0' != z) continue;
      State u = child(s, z); steps++; if (step(u)) B.push_back(u);
    }
    A.swap(B); if (A.size() > 200000) break;
  }
  int cores = max(1u, thread::hardware_concurrency()); atomic<size_t> next{0}; vector<Result> r(cores); vector<thread> th;
  for (int h = 0; h < cores; h++) th.emplace_back([&, h] { for (size_t j; !halt && (j = next++) < A.size();) search(A[j], r[h]); });
  for (auto& t : th) t.join();
  Result q; for (auto& x : r) { steps += x.steps; q.last = max(q.last, x.last); q.on |= x.on; }
  printf("levels %d..%d from %s%s%s: %s, %llu steps, last tick %d, %.0f%% of %zu pieces, %.0fs\n", v, top, p.c_str(), wbw ? " wbw" : "", nomono ? " nomono" : "",
         halt ? "STOPPED (time)" : q.on ? "A BRANCH GOES ON" : "EVERY BRANCH ENDS", steps, q.last, 100.0 * min(next.load(), A.size()) / max<size_t>(1, A.size()), A.size(), now());
}
