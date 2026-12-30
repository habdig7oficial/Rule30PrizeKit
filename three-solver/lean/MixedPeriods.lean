import Ruliology.CellularAutomata.Rule30PairEcho
/-! # Mixed periods of the machine `Three`

Draft, shared before submission. One theorem, `no_period_pow`, about the center column when the left half starts white and the right half is free. It excludes periods
`2^a p^e` for many odd `p`. The file needs the module `Rule30PairEcho` of pull request 901. The first section, up to `settle`, is copied from `Rule30PairWindow` of
pull request 906, so that the file compiles with 901 alone.
`Three` is not Rule 30: Rule 90 acts left of cell -1. Nothing here decides whether the center column of Rule 30 repeats. -/
namespace Ruliology.CellularAutomata.Rule30PairEcho
open Rule30Jen (nodup_map_of_inj)
open Rule30NinetyWest (sum sum_add sum_congr perm_map)
variable {c : Int → Bool} {k1 a p N : Nat}

/-! ### All levels from the power of two in the period on -/

/-- xor of `f (t - 2^(k+i))` for `i < l` -/
def Tail (f : Int → Bool) (k : Nat) : Nat → Int → Bool
  | 0, _ => false
  | l+1, t => xor (Tail f k l t) (f (t - 2^(k+l)))

theorem S_add (f : Int → Bool) (k l : Nat) (t : Int) : S f (k+l) t = xor (S f k t) (Tail f k l t) := by
  induction l with
  | zero => simp [Tail]
  | succ l ih => rw [show k + (l+1) = (k+l)+1 by omega, S, ih, Tail, Bool.xor_assoc]

/-- a doubling that returns: `2^(i+d)` and `2^i` agree modulo `2^v o` from `i = v` on -/
theorem back (v : Nat) {o : Nat} (odd : o % 2 = 1) : ∃ d, 0 < d ∧ ∀ i, v ≤ i → ∃ q : Int, (2:Int)^(i+d) = 2^i + ((2^v*o : Nat):Int) * q := by
  obtain ⟨d, d0, q, hq⟩ := pow_one odd 1
  refine ⟨d, d0, fun n hn => ⟨((2^(n-v)*q : Nat):Int), ?_⟩⟩
  have : 2^(n+d) = 2^n + 2^v*o*(2^(n-v)*q) := by
    have p : 2^n = 2^v*2^(n-v) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.pow_add, hq, Nat.mul_add, Nat.mul_one]; congr 1
    rw [p]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact_mod_cast this

theorem level (P : Nat) {c : Int → Bool} (per : ∀ a, c (a+P) = c a) {v o : Nat} (hP : P = 2^v*o) (odd : o % 2 = 1) :
    ∃ d, 0 < d ∧ ∀ k, v ≤ k → ∀ m t, S (two c) (k + m*(d+d)) t = S (two c) k t := by
  obtain ⟨d, d0, h⟩ := back v odd
  have one : ∀ i, v ≤ i → ∀ t, two c (t - 2^(i+d)) = two c (t - 2^i) := fun i hi t => by
    obtain ⟨q, e⟩ := h i hi
    rw [e, show t - (2^i + ((2^v*o : Nat):Int)*q) = t - 2^i + (P:Int)*(-q) by rw [hP, Int.mul_neg]; omega, two_per per]
  have tail : ∀ k, v ≤ k → ∀ l t, Tail (two c) (k+d) l t = Tail (two c) k l t := fun k hk l t => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Tail, Tail, ih, show k+d+l = k+l+d by omega, one _ (by omega)]
  refine ⟨d, d0, fun k hk m t => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m+1)*(d+d) = (k + m*(d+d)) + d + d by rw [Nat.add_mul]; omega, S_add, S_add, tail _ (by omega), ih]
    cases S (two c) k t <;> cases Tail (two c) (k + m*(d+d)) d t <;> rfl

/-- **The rules of a repeating center hold from level `v` on**, where `2^v` is the largest power of two in the period. -/
theorem settle {P : Nat} {c : Int → Bool} {k1 v o : Nat} (w : Word P c k1) (hP : P = 2^v*o) (odd : o % 2 = 1) : Word P c v := by
  obtain ⟨d, d0, h⟩ := level P w.per hP odd
  have big : ∀ k, k1 ≤ k + k1*(d+d) := fun k => by
    have := Nat.le_mul_of_pos_right k1 (show 0 < d+d by omega); omega
  refine ⟨w.pos, w.per, fun k a hk b => ?_, fun k a hk b b' r => ?_⟩
  · rw [← h k hk k1]; exact w.black _ a (big k) b
  · rw [← h k hk k1] at r ⊢; exact w.mono _ a (big k) b b' r

/-! ### Sums over a residue class and over a triangle -/

theorem sum_list (f : Nat → Nat) (n : Nat) : sum f n = (((List.range n).map Int.ofNat).map fun a => f a.toNat).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ← ih]; simp [sum]

theorem sum_ext {f g : Nat → Nat} {n : Nat} (h : ∀ t, t < n → f t = g t) : sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih (fun t a => h t (by omega)), h n (by omega)]

theorem sum_mul (f : Nat → Nat) (m n : Nat) : sum (fun t => m * f t) n = m * sum f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih, Nat.mul_add]

theorem sum_swap (f : Nat → Nat → Nat) (m n : Nat) : sum (fun s => sum (f s) n) m = sum (fun r => sum (fun s => f s r) m) n := by
  induction m with
  | zero => simp only [sum]; induction n with
    | zero => rfl
    | succ n ih => simp [sum, ← ih]
  | succ m ih => rw [sum, ih, ← sum_add]; exact sum_congr (fun _ => rfl) n

/-- **A residue class is counted once.** If `φ 0, …, φ (n-1)` stand in the class `z` modulo `p` and are different modulo `p n`, the sum of a function with period `p n`
over them is its sum over the class. -/
theorem class_sum {p n : Nat} (hn : 0 < n) {g : Int → Nat} (per : ∀ y q : Int, g (y + ((p*n : Nat):Int)*q) = g y) {φ : Nat → Int} {z : Int}
    (cl : ∀ r, ∃ t : Int, φ r = z + p*t) (inj : ∀ r, r < n → ∀ s, s < n → ((p*n : Nat):Int) ∣ φ r - φ s → r = s) :
    sum (fun r => g (φ r)) n = sum (fun t => g (z + p*(t:Int))) n := by
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice cl
  have pos : (0:Int) < n := by omega
  let f : Int → Int := fun a => τ a.toNat % n
  have mem : ∀ a, a ∈ (List.range n).map Int.ofNat ↔ 0 ≤ a ∧ a < n := fun a => by
    constructor
    · intro h; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h; have := List.mem_range.1 hb
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 this⟩
    · intro h; exact List.mem_map.2 ⟨a.toNat, List.mem_range.2 (by omega), Int.toNat_of_nonneg h.1⟩
  have pm := perm_map (l := (List.range n).map Int.ofNat) (f := f) (nodup_map_of_inj _ List.nodup_range fun a _ b _ h => Int.ofNat.inj h)
    (fun a _ => (mem _).2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ pos⟩) (fun a ha b hb e => by
      have ha := (mem a).1 ha; have hb := (mem b).1 hb
      obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (show τ a.toNat % n = τ b.toNat % n from e))
      have := inj a.toNat (by omega) b.toNat (by omega) ⟨w, by
        rw [hτ, hτ, Int.natCast_mul, Int.mul_assoc, ← hw, Int.mul_sub]; omega⟩
      omega)
  rw [sum_list, sum_list, ← (pm.map fun a => g (z + p*((a.toNat : Nat):Int))).sum_nat]
  congr 1
  rw [List.map_map (g := fun a => g (z + p*((a.toNat : Nat):Int))) (f := f)]
  refine List.map_congr_left fun a ha => ?_
  show g (φ a.toNat) = g (z + p*(((f a).toNat : Nat):Int))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), hτ]
  have e := Int.emod_add_mul_ediv (τ a.toNat) n
  rw [← per (z + p*(τ a.toNat % n)) (τ a.toNat / n)]
  congr 1
  rw [Int.natCast_mul, Int.mul_assoc, Int.add_assoc, ← Int.mul_add, e]

theorem sum_window {G : Nat → Nat} (n m : Nat) : sum (fun d => G (m+1+d)) n + G m = sum (fun d => G (m+d)) n + G (m+n) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, sum]; rw [show m+1+n = m+(n+1) by omega]; omega

/-- **The triangle.** A square table (periodic in `r`) whose rows, columns and diagonals all have the same even sum has an even sum below the diagonal, if its size is odd. -/
theorem triangle {U : Nat → Nat → Nat} {n T : Nat} (odd : n % 2 = 1) (even : T % 2 = 0) (per : ∀ s r, U s (r+n) = U s r)
    (row : ∀ s, sum (U s) n = T) (column : ∀ r, sum (fun s => U s r) n = T) (diag : ∀ d, sum (fun s => U s (s+d)) n = T) :
    sum (fun s => sum (U s) (s+1)) n % 2 = 0 := by
  have w1 : ∀ s m, sum (fun d => U s (m+d)) n = T := fun s m => by
    induction m with
    | zero => rw [← row s]; exact sum_congr (fun d => by rw [Nat.zero_add]) n
    | succ m ih => have := sum_window (G := U s) n m; rw [per, ih] at this; omega
  have w2 : ∀ s m, sum (fun d => U s (m+d) * (m+d)) n = sum (fun r => U s r * r) n + n * sum (U s) m := fun s m => by
    induction m with
    | zero => simp only [sum, Nat.mul_zero, Nat.add_zero]; exact sum_congr (fun d => by rw [Nat.zero_add]) n
    | succ m ih =>
      have := sum_window (G := fun r => U s r * r) n m
      simp only [per] at this
      rw [ih, Nat.mul_add] at this
      rw [sum, Nat.mul_add, Nat.mul_comm n (U s m)]; omega
  -- the weighted sum over the table, in two ways
  have t1 : sum (fun s => sum (fun d => U s (s+d) * (s+d)) n) n = sum (fun r => T*r) n + n * sum (fun s => sum (U s) s) n := by
    rw [sum_congr (fun s => w2 s s), sum_add, sum_mul, sum_swap]
    congr 1
    refine sum_congr (fun r => ?_) n
    rw [sum_congr (fun s => Nat.mul_comm (U s r) r), sum_mul, column, Nat.mul_comm]
  have t2 : sum (fun s => sum (fun d => U s (s+d) * (s+d)) n) n = sum (fun s => T*s) n + sum (fun d => T*d) n := by
    have : ∀ s, sum (fun d => U s (s+d) * (s+d)) n = T*s + sum (fun d => d * U s (s+d)) n := fun s => by
      rw [sum_congr (g := fun d => s * U s (s+d) + d * U s (s+d)) (fun d => by rw [Nat.mul_add, Nat.mul_comm _ s, Nat.mul_comm _ d]), sum_add, sum_mul, w1, Nat.mul_comm]
    rw [sum_congr this, sum_add, sum_swap]
    congr 1
    refine sum_congr (fun d => ?_) n
    rw [sum_mul, diag, Nat.mul_comm]
  have key : n * sum (fun s => sum (U s) s) n = T * sum (fun d => d) n := by rw [← sum_mul (fun d => d) T]; omega
  have low : sum (fun s => sum (U s) s) n % 2 = 0 := by
    have e1 : (n * sum (fun s => sum (U s) s) n) % 2 = sum (fun s => sum (U s) s) n % 2 := by rw [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod]
    have e2 : (T * sum (fun d => d) n) % 2 = 0 := by rw [Nat.mul_mod, even, Nat.zero_mul]
    rw [← e1, key, e2]
  have e : sum (fun s => sum (U s) (s+1)) n = sum (fun s => sum (U s) s) n + T := by
    rw [show (fun s => sum (U s) (s+1)) = fun s => sum (U s) s + U s s from rfl, sum_add]
    congr 1
    rw [← diag 0]
    exact sum_congr (fun s => by rw [Nat.add_zero]) n
  omega

/-- if all `n` terms are odd and `n` is odd, the sum is odd -/
theorem sum_odd {f : Nat → Nat} {n : Nat} (h : ∀ s, s < n → f s % 2 = 1) : sum f n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih => have := ih (fun s a => h s (by omega)); have := h n (by omega); rw [sum]; omega

theorem sum_single {h : Nat → Nat} {i0 : Nat} (z : ∀ i, i ≠ i0 → h i = 0) (n : Nat) : sum h n = if i0 < n then h i0 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, ih]
    by_cases e : i0 < n
    · rw [ite_eq_left e, ite_eq_left (by omega), z n (by omega), Nat.add_zero]
    · by_cases e' : n = i0
      · subst e'; rw [ite_eq_right e, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right e, ite_eq_right (by omega), z n e']

theorem sum_append (h : Nat → Nat) (m l : Nat) : sum h (m+l) = sum h m + sum (fun i => h (m+i)) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← Nat.add_assoc, sum, ih, sum]; omega

/-- a sum whose terms sit at `i0, i0+q, i0+2q, …` -/
theorem sum_blocks {h : Nat → Nat} {i0 j q : Nat} (i0j : i0 < j) (jq : j ≤ q) (z : ∀ i, h i ≠ 0 → i % q = i0 % q) (s : Nat) :
    sum h (j + q*s) = sum (fun r => h (i0 + q*r)) (s+1) := by
  have near : ∀ m, m % q = j % q → ∀ i, i < q → h (m+i) ≠ 0 → m + i = m + (q - j + i0) := fun m hm i hi ne => by
    have e := z _ ne
    rw [Nat.add_mod, hm, ← Nat.add_mod] at e
    have e1 := Nat.div_add_mod (j+i) q; have e2 : i0 % q = i0 := Nat.mod_eq_of_lt (by omega)
    rw [e, e2] at e1
    have : (j+i)/q < 2 := Nat.div_lt_of_lt_mul (by omega)
    generalize (j+i)/q = w at this e1
    rcases (show w = 0 ∨ w = 1 by omega) with c' | c' <;> subst c' <;> omega
  induction s with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, sum, Nat.zero_add]
    have : ∀ i, i < j → h i ≠ 0 → i = i0 := fun i hi ne => by
      have := z i ne; rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rw [sum_ext (g := fun i => if i = i0 then h i0 else 0) (fun i hi => by
      by_cases e : i = i0
      · subst e; simp
      · rw [ite_eq_right e]; exact Classical.byContradiction fun c' => e (this i hi c')), sum_single (i0 := i0) (fun i e => ite_eq_right e)]
    simp [i0j]
  | succ s ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, sum_append, ih, sum]
    congr 1
    have at0 : i0 + q*(s+1) = j + q*s + (q - j + i0) := by rw [Nat.mul_succ]; omega
    have md : (j + q*s) % q = j % q := by rw [Nat.add_mul_mod_self_left]
    show _ = h (i0 + q*(s+1))
    rw [at0, sum_ext (g := fun i => if i = q - j + i0 then h (j + q*s + (q-j+i0)) else 0) (fun i hi => by
      by_cases e : i = q - j + i0
      · subst e; simp
      · rw [ite_eq_right e]; exact Classical.byContradiction fun c' => e (by have := near _ md i hi c'; omega)),
      sum_single (i0 := q - j + i0) (fun i e => ite_eq_right e)]
    rw [ite_eq_left (show q - j + i0 < q by omega)]; simp

/-! ### Powers of two modulo powers of an odd number -/

theorem coprime_two_pow (odd : p % 2 = 1) (i : Nat) : Nat.Coprime p (2^i) :=
  Nat.Coprime.pow_right i (by rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, odd]; rfl)

theorem dvd_row (odd : p % 2 = 1) {n : Int} (h : (p:Int) ∣ ((2^a : Nat):Int) * n) : (p:Int) ∣ n := by
  have h := Int.ofNat_dvd_left.1 h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  exact Int.ofNat_dvd_left.2 ((coprime_two_pow odd a).dvd_of_dvd_mul_left h)

/-- `(1+x)^n` up to the second order -/
theorem binom2 (x : Nat) : ∀ n : Nat, ∃ T B, (1+x)^n = 1 + n*x + x*x*T ∧ 2*T + n = n*n + x*B := by
  intro n; induction n with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨T, B, h1, h2⟩ := ih
    refine ⟨T + n + x*T, B + 2*T, ?_, ?_⟩
    · rw [Nat.pow_succ, h1]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have e1 : n*x*x = x*x*n := by rw [Nat.mul_comm n x, Nat.mul_assoc, Nat.mul_comm n x, ← Nat.mul_assoc]
      have e2 : x*x*T*x = x*x*(x*T) := by rw [Nat.mul_assoc (x*x), Nat.mul_comm T x]
      rw [e1, e2]; omega
    · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have e3 : x*(2*T) = 2*(x*T) := Nat.mul_left_comm _ _ _
      omega

/-- one more power of `p` -/
theorem lift_pow {p r : Nat} (odd : p % 2 = 1) (hr : 1 ≤ r) {M u : Nat} (h : 2^M = 1 + p^r*u) :
    ∃ v, 2^(M*p) = 1 + p^(r+1)*(u + p*v) := by
  obtain ⟨T, B, h1, h2⟩ := binom2 (p^r*u) p
  obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  have dT : p ∣ T := by
    refine (coprime_two_pow odd 1).dvd_of_dvd_mul_left ((Nat.dvd_add_right (Nat.dvd_refl p)).1 ?_)
    rw [Nat.pow_one, Nat.add_comm, h2]
    refine Nat.dvd_add (Nat.dvd_mul_right _ _) ⟨p^s*u*B, ?_⟩
    rw [Nat.pow_succ]; simp only [Nat.mul_left_comm, Nat.mul_comm]
  obtain ⟨w, rfl⟩ := dT
  refine ⟨p^s*u*u*w, ?_⟩
  rw [Nat.pow_mul, h, h1]
  simp only [Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- every nonzero residue modulo `p` is a power of two or minus a power of two -/
def Signed (p : Nat) : Prop := ∀ y, y % p ≠ 0 → ∃ j, 2^j % p = y % p ∨ (2^j + y) % p = 0

/-- a shortest `L ≥ 1` with `2^L = 1` modulo `p` -/
theorem order (odd : p % 2 = 1) : ∃ L, 0 < L ∧ 2^L % p = 1 % p ∧ ∀ i, 0 < i → i < L → 2^i % p ≠ 1 % p := by
  obtain ⟨n, hn, q, e⟩ := pow_one odd 1
  have ex : ∃ n, 0 < n ∧ 2^n % p = 1 % p := ⟨n, by omega, by rw [e, Nat.add_mul_mod_self_left]⟩
  have main : ∀ n, 0 < n → 2^n % p = 1 % p → ∃ L, 0 < L ∧ 2^L % p = 1 % p ∧ ∀ i, 0 < i → i < L → 2^i % p ≠ 1 % p := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos h
      by_cases s : ∃ i, 0 < i ∧ i < n ∧ 2^i % p = 1 % p
      · obtain ⟨i, a, b, c⟩ := s; exact ih i b a c
      · exact ⟨n, pos, h, fun i a b c => s ⟨i, a, b, c⟩⟩
  obtain ⟨n, a, b⟩ := ex; exact main n a b

theorem inverse (odd : p % 2 = 1) (g : Signed p) {u : Nat} (hu : u % p ≠ 0) : ∃ v, (u*v) % p = 1 % p := by
  obtain ⟨j, hj⟩ := g u hu
  obtain ⟨l, hl, q, e⟩ := pow_one odd j
  have pw : 2^j * 2^(l-j) = 1 + p*q := by rw [← Nat.pow_add, show j + (l-j) = l by omega, e]
  rcases hj with h | h
  · exact ⟨2^(l-j), by rw [Nat.mul_mod, ← h, ← Nat.mul_mod, pw, Nat.add_mul_mod_self_left]⟩
  · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h
    obtain ⟨p', rfl⟩ : ∃ p', p = p'+1 := ⟨p-1, by omega⟩
    refine ⟨p' * 2^(l-j), ?_⟩
    have e1 : (p'+1)*(m*2^(l-j)) = 1 + (p'+1)*q + u*2^(l-j) := by rw [← Nat.mul_assoc, ← hm, Nat.add_mul, pw]
    have e2 : u*(p'*2^(l-j)) + u*2^(l-j) = (p'+1)*(u*2^(l-j)) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
    have e3 : u*(p'*2^(l-j)) + (p'+1)*(m*2^(l-j)) = 1 + (p'+1)*(q + u*2^(l-j)) := by rw [Nat.mul_add]; omega
    rw [← Nat.add_mul_mod_self_left (u*(p'*2^(l-j))) (p'+1) (m*2^(l-j)), e3, Nat.add_mul_mod_self_left]

theorem dvd_cancel (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) {u r : Nat} (hu : u % p ≠ 0) (h : p ∣ r*u) : p ∣ r := by
  obtain ⟨v, hv⟩ := inverse odd g hu
  rw [Nat.mod_eq_of_lt p1] at hv
  have e := Nat.div_add_mod (u*v) p
  rw [hv] at e
  have h2 : p ∣ r*(u*v) := by rw [← Nat.mul_assoc]; exact Nat.dvd_mul_right_of_dvd h v
  rw [← e, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at h2
  exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 h2

/-- the shortest `q` with `2^q = 1` modulo `p`; for `E ≠ 0` also `2^q ≠ 1` modulo `p^2` -/
structure Base (p q E : Nat) : Prop where
  pos : 0 < q
  one : ∃ u, 2^q = 1 + p*u ∧ (E = 0 ∨ u % p ≠ 0)
  least : ∀ i, 2^i % p = 1 → i % q = 0

theorem base {E : Nat} (odd : p % 2 = 1) (p1 : 1 < p) (w : E = 0 ∨ ∃ i, 2^i % p = 1 ∧ 2^i % p^2 ≠ 1) : ∃ q, Base p q E := by
  obtain ⟨q, q0, h1, least⟩ := order odd
  rw [Nat.mod_eq_of_lt p1] at h1 least
  have lst : ∀ i, 2^i % p = 1 → i % q = 0 := fun i hi => by
    refine Classical.byContradiction fun ne => least (i % q) (by omega) (Nat.mod_lt _ q0) ?_
    have e := Nat.div_add_mod i q
    have : 2^i % p = 2^(i%q) % p := by
      conv => lhs; rw [← e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, h1, Nat.one_pow, Nat.mod_eq_of_lt p1, Nat.one_mul, Nat.mod_mod]
    rw [← this, hi]
  refine ⟨q, q0, ⟨2^q/p, ?_, w.imp id fun ⟨i, f, w⟩ c' => w ?_⟩, lst⟩
  · have := Nat.div_add_mod (2^q) p; omega
  · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero c'
    have e := Nat.div_add_mod (2^q) p
    rw [h1, hu, ← Nat.mul_assoc, ← Nat.pow_two] at e
    obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero (lst _ f)
    have big : 1 < p^2 := by rw [Nat.pow_two]; exact Nat.lt_of_lt_of_le p1 (Nat.le_mul_of_pos_left p (by omega))
    rw [hd, Nat.pow_mul, ← e, Nat.pow_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt big, Nat.one_pow, Nat.mod_eq_of_lt big]

/-- `2^(q p^r)` is `1` modulo `p^(r+1)` and no further -/
theorem Base.exact {q E : Nat} (b : Base p q E) (odd : p % 2 = 1) (r : Nat) : ∃ u, 2^(q*p^r) = 1 + p^(r+1)*u ∧ (E = 0 ∨ u % p ≠ 0) := by
  induction r with
  | zero => simpa using b.one
  | succ r ih =>
    obtain ⟨u, h, hu⟩ := ih
    obtain ⟨v, hv⟩ := lift_pow odd (by omega) h
    exact ⟨u + p*v, by rw [Nat.pow_succ, ← Nat.mul_assoc, hv], hu.imp id fun h => by rwa [Nat.add_mul_mod_self_left]⟩

/-- the powers `2^(q r)`, `r < p^e`, are different modulo `p^(e+1)` -/
theorem Base.order {q E : Nat} (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (e : Nat) (he : e ≤ E) :
    ∀ r, p^(e+1) ∣ 2^(q*r) - 1 → p^e ∣ r := by
  induction e with
  | zero => intro r _; simp
  | succ e ih =>
    intro r h
    obtain ⟨r', rfl⟩ := ih (by omega) r (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) h)
    obtain ⟨u, hu, un⟩ := b.exact odd e
    obtain ⟨T, B, h1, _⟩ := binom2 (p^(e+1)*u) r'
    rw [← Nat.mul_assoc, Nat.pow_mul, hu, h1] at h
    have e1 : 1 + r'*(p^(e+1)*u) + p^(e+1)*u*(p^(e+1)*u)*T - 1 = p^(e+1)*(r'*u + p*(p^e*u*u*T)) := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
      simp only [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [e1, Nat.pow_succ p (e+1)] at h
    have h2 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h
    have h3 := dvd_cancel odd p1 g (un.resolve_left (by omega)) ((Nat.dvd_add_left (Nat.dvd_mul_right _ _)).1 h2)
    rw [Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ h3

/-- modulo `N`, every number that `p` does not divide is a power of two or minus a power of two; here for integers -/
def SignedOff (p N : Nat) : Prop := ∀ z : Int, ¬ (p:Int) ∣ z → ∃ j, (N:Int) ∣ z - 2^j ∨ (N:Int) ∣ z + 2^j

theorem signed_lift {q E : Nat} (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (e : Nat) (he : e ≤ E) : SignedOff p (p^(e+1)) := by
  induction e with
  | zero =>
    intro z hz
    have n0 := Int.emod_nonneg z (show (p:Int) ≠ 0 by omega)
    have lt := Int.emod_lt_of_pos z (show (0:Int) < p by omega)
    have em := Int.emod_add_mul_ediv z p
    obtain ⟨j, h⟩ := g (z % p).toNat (fun c' => hz (by
      rw [Nat.mod_eq_of_lt (by omega)] at c'; exact Int.dvd_of_emod_eq_zero (by omega)))
    refine ⟨j, ?_⟩
    rw [Nat.zero_add, Nat.pow_one]
    rcases h with h | h
    · left
      have := congrArg (Nat.cast (R := Int)) h
      rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg n0, Int.emod_emod] at this
      have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 this.symm)
      rwa [Int.natCast_pow] at this
    · right
      have := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero h)
      rw [Int.natCast_add, Int.toNat_of_nonneg n0, Int.natCast_pow] at this
      have := Int.dvd_add this (Int.dvd_mul_right (p:Int) (z/p))
      rwa [show (((2:Nat):Int)^j + z % p + p*(z/p)) = z + 2^j by show (2:Int)^j + _ + _ = _; omega] at this
  | succ e ih =>
    -- it is enough to improve `z = 2^j` modulo `p^(e+1)` to `z = 2^j'` modulo `p^(e+2)`
    have up : ∀ z : Int, ∀ j, ((p^(e+1) : Nat):Int) ∣ z - 2^j → ∃ j', ((p^(e+1+1) : Nat):Int) ∣ z - 2^j' := by
      intro z j ⟨t, ht⟩
      obtain ⟨u, hu, un⟩ := b.exact odd e
      have un' : (2^j*u) % p ≠ 0 := fun c' => un.resolve_left (by omega) (Nat.mod_eq_zero_of_dvd ((coprime_two_pow odd j).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero c')))
      obtain ⟨v, hv⟩ := inverse odd g un'
      have n0 := Int.emod_nonneg t (show (p:Int) ≠ 0 by omega)
      -- `s` solves `2^j u s = t` modulo `p`
      let s := v * (t % p).toNat
      have sol : ∃ w : Int, t = ((2^j*u*s : Nat):Int) + p*w := by
        have k1 : (2^j*u*s) % p = (t % p).toNat % p := by
          show (2^j*u*(v*(t % p).toNat)) % p = _
          rw [← Nat.mul_assoc, Nat.mul_mod, hv, ← Nat.mul_mod, Nat.one_mul]
        have k2 := congrArg (Nat.cast (R := Int)) k1
        rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg n0, Int.emod_emod] at k2
        obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 k2.symm)
        exact ⟨w, by omega⟩
      obtain ⟨w, hw⟩ := sol
      obtain ⟨T, B, b1, _⟩ := binom2 (p^(e+1)*u) s
      refine ⟨j + q*p^e*s, w - ((2^j*p^e*u*u*T : Nat):Int), ?_⟩
      have x1 : 2^(j+q*p^e*s) = 2^j + p^(e+1)*(2^j*u*s) + p^(e+1+1)*(2^j*p^e*u*u*T) := by
        rw [Nat.pow_add, Nat.pow_mul 2 (q*p^e), hu, b1]
        generalize s = s
        simp only [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have x2 := congrArg (Nat.cast (R := Int)) x1
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul (p^(e+1)), Int.natCast_mul (p^(e+1+1)), Int.natCast_pow, Int.natCast_pow] at x2
      have x3 : ((p^(e+1) : Nat):Int)*t = ((p^(e+1) : Nat):Int)*((2^j*u*s : Nat):Int) + ((p^(e+1+1) : Nat):Int)*w := by
        rw [hw, Int.mul_add, Nat.pow_succ p (e+1), Int.natCast_mul (p^(e+1)) p, Int.mul_assoc]
      rw [Int.mul_sub]
      change (2:Int)^(j+q*p^e*s) = (2:Int)^j + _ + _ at x2
      omega
    intro z hz
    obtain ⟨j, h | h⟩ := ih (by omega) z hz
    · obtain ⟨j', h'⟩ := up z j h; exact ⟨j', Or.inl h'⟩
    · obtain ⟨j', h'⟩ := up (-z) j (by rw [show -z - 2^j = -(z + 2^j) by omega]; exact Int.dvd_neg.2 h)
      exact ⟨j', Or.inr (by rw [show z + 2^j' = -(-z - 2^j') by omega]; exact Int.dvd_neg.2 h')⟩

/-! ### A quiet row -/

/-- two pairs at places that differ by a multiple of `2^a` stand in the same row modulo `p` -/
theorem pair_row (g : SignedOff p N) (d : Word (2^a*N) c a) {x y : Int}
    (hx : two c x = true) (hy : two c y = true) {w : Int} (h : x - y = ((2^a : Nat):Int)*w) : (p:Int) ∣ w := by
  refine Classical.byContradiction fun n => ?_
  have pw : ∀ j, (2:Int)^(a+j) = ((2^a : Nat):Int)*2^j := fun j => by rw [Int.pow_add, Int.natCast_pow]; rfl
  obtain ⟨j, ⟨q, hq⟩ | ⟨q, hq⟩⟩ := g w n
  · have := avoid d (k := a+j) (by omega) (two_black hx)
    rw [pw, show x - ((2^a : Nat):Int)*2^j = y + ((2^a*N : Nat):Int)*q by
      rw [Int.natCast_mul, Int.mul_assoc, ← hq, Int.mul_sub]; omega, two_per d.per, hy] at this
    cases this
  · have := avoid d (k := a+j) (by omega) (two_black hy)
    rw [pw, show y - ((2^a : Nat):Int)*2^j = x + ((2^a*N : Nat):Int)*(-q) by
      rw [Int.mul_neg, Int.natCast_mul, Int.mul_assoc, ← hq, Int.mul_add]; omega, two_per d.per, hx] at this
    cases this

theorem S_split (f : Int → Bool) (x : Int) (a m : Nat) :
    S f (a+m) x = xor (S f a x) (decide (sum (fun i => if f (x - 2^(a+i)) = true then 1 else 0) m % 2 = 1)) := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    rw [← Nat.add_assoc, S, ih, sum]
    generalize sum _ m = s
    cases f (x - 2^(a+m)) with
    | false => simp
    | true =>
      rcases Nat.mod_two_eq_zero_or_one s with h | h
      · have h2 : (s+1) % 2 = 1 := by omega
        simp [h, h2]
      · have h2 : (s+1) % 2 = 0 := by omega
        simp [h, h2]

section
variable {q E : Nat}

theorem Base.class (b : Base p q E) (s : Nat) : ∃ m : Nat, 2^(q*s) = 1 + p*m := by
  obtain ⟨u, hu, _⟩ := b.one
  obtain ⟨T, _, h, _⟩ := binom2 (p*u) s
  refine ⟨s*u + u*(p*u)*T, ?_⟩
  rw [Nat.pow_mul, hu, h]; simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]

/-- a shift of the exponent by a multiple of `q` keeps the class modulo `p` -/
theorem Base.shift (b : Base p q E) (i s : Nat) : (p:Int) ∣ (2:Int)^(i+q*s) - 2^i := by
  obtain ⟨m, hm⟩ := b.class s
  refine ⟨((2^i*m : Nat):Int), ?_⟩
  have := congrArg (Nat.cast (R := Int)) (show 2^(i+q*s) = 2^i + p*(2^i*m) by rw [Nat.pow_add, hm, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm])
  rw [Int.natCast_add, Int.natCast_mul p, Int.natCast_pow, Int.natCast_pow] at this
  change (2:Int)^(i+q*s) = (2:Int)^i + _ at this
  omega

theorem dvd_pow_sub {M i k : Nat} (h : (M:Int) ∣ (2:Int)^(i+k) - 2^i) (cop : Nat.Coprime M (2^i)) : M ∣ 2^k - 1 := by
  refine cop.dvd_of_dvd_mul_left ?_
  rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, ← Int.natCast_dvd_natCast, Int.natCast_sub (Nat.pow_le_pow_right (by decide) (by omega)), Int.natCast_pow, Int.natCast_pow]
  exact h

theorem Base.same (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) {i j : Nat} (h : (p:Int) ∣ (2:Int)^i - 2^j) : i % q = j % q := by
  have main : ∀ i k, (p:Int) ∣ (2:Int)^(i+k) - 2^i → (i+k) % q = i % q := fun i k h => by
    obtain ⟨w, hw⟩ := dvd_pow_sub h (coprime_two_pow odd i)
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (b.least k (by rw [show 2^k = 1 + p*w by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1]))
    rw [hm, Nat.add_mul_mod_self_left]
  rcases Nat.le_total j i with l | l
  · have := main j (i-j) (by rwa [show j + (i-j) = i by omega]); rwa [show j + (i-j) = i by omega] at this
  · have := main i (j-i) (by rw [show i + (j-i) = j by omega, show (2:Int)^j - 2^i = -(2^i - 2^j) by omega]; exact Int.dvd_neg.2 h)
    rw [show i + (j-i) = j by omega] at this; exact this.symm

/-- the powers `2^(i + q r)`, `r < p^E`, are different modulo `p^(E+1)` -/
theorem Base.inj (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (i : Nat) {r s : Nat} (hr : r < p^E) (hs : s < p^E)
    (h : ((p^(E+1) : Nat):Int) ∣ (2:Int)^(i+q*r) - 2^(i+q*s)) : r = s := by
  have cop : ∀ m, Nat.Coprime (p^(E+1)) (2^m) := fun m => Nat.Coprime.pow_left _ (coprime_two_pow odd m)
  have main : ∀ r k, r + k < p^E → ((p^(E+1) : Nat):Int) ∣ (2:Int)^(i+q*(r+k)) - 2^(i+q*r) → k = 0 := fun r k lt h => by
    have := b.order odd p1 g E (Nat.le_refl E) k (dvd_pow_sub (i := i+q*r) (by rwa [Nat.mul_add, ← Nat.add_assoc] at h) (cop _))
    rcases Nat.eq_zero_or_pos k with z | z
    · exact z
    · have := Nat.le_of_dvd z this; omega
  rcases Nat.le_total s r with l | l
  · have := main s (r-s) (by omega) (by rwa [show s + (r-s) = r by omega]); omega
  · have := main r (s-r) (by omega) (by
      rw [show r + (s-r) = s by omega, show (2:Int)^(i+q*s) - 2^(i+q*r) = -(2^(i+q*r) - 2^(i+q*s)) by omega]; exact Int.dvd_neg.2 h)
    omega

/-- **A quiet level.** In every class of rows some row hears nothing from far: at the place `t + 2^k` the sum over all delays below `2^k` is the sum over the near ones. -/
theorem quiet (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (d : Word (2^a*p^(E+1)) c a) (t : Int) {J : Nat} (hJ : a ≤ J) :
    ∃ k, a ≤ k ∧ k % q = J % q ∧ S (two c) k (t + 2^k) = S (two c) a (t + 2^k) := by
  refine Classical.byContradiction fun no => ?_
  have on : p^(E+1) % 2 = 1 := by rw [Nat.pow_mod, odd]; simp
  have on' : p^E % 2 = 1 := by rw [Nat.pow_mod, odd]; simp
  have n0 : 0 < p^E := Nat.pow_pos (by omega)
  have gN := signed_lift b odd p1 g E (Nat.le_refl E)
  have q0 := b.pos
  let j := (J - a) % q
  have jq : j < q := Nat.mod_lt _ q0
  have cls : ∀ s, (a + j + q*s) % q = J % q := fun s => by
    have e1 := Nat.div_add_mod (J-a) q
    rw [Nat.add_mul_mod_self_left, ← Nat.add_mul_mod_self_left (a+j) q ((J-a)/q)]; congr 1
    show a + (J-a) % q + _ = J; omega
  -- `h s i = 1`: the row at level `a + j + q s` hears a pair at the delay `2^(a+i)`
  let h : Nat → Nat → Nat := fun s i => if two c (t + 2^(a+j+q*s) - 2^(a+i)) = true then 1 else 0
  have far : ∀ s, sum (h s) (j + q*s) % 2 = 1 := fun s => by
    refine Classical.byContradiction fun c' => no ⟨a+j+q*s, by omega, cls s, ?_⟩
    have := S_split (two c) (t + 2^(a+j+q*s)) a (j+q*s)
    rw [← Nat.add_assoc] at this
    rw [this]
    show xor _ (decide (sum (h s) (j+q*s) % 2 = 1)) = _
    simp [c']
  obtain ⟨i0, i0j, h0⟩ : ∃ i0, i0 < j ∧ h 0 i0 ≠ 0 := by
    refine Classical.byContradiction fun c' => ?_
    have := far 0
    rw [Nat.mul_zero, Nat.add_zero, sum_ext (g := fun _ => 0 * 0) (fun i hi => Classical.byContradiction fun ne => c' ⟨i, hi, ne⟩), sum_mul] at this
    simp at this
  have true_of : ∀ s i, h s i ≠ 0 → two c (t + 2^(a+j+q*s) - 2^(a+i)) = true := fun s i ne => by
    cases v : two c (t + 2^(a+j+q*s) - 2^(a+i)) with
    | true => rfl
    | false => exact (ne (by show (if _ then 1 else 0) = 0; rw [v]; rfl)).elim
  have pw : ∀ i, (2:Int)^(a+i) = ((2^a : Nat):Int)*2^i := fun i => by rw [Int.pow_add, Int.natCast_pow]; rfl
  -- all far pairs that are heard stand in one class
  have one : ∀ s i, h s i ≠ 0 → i % q = i0 % q := fun s i ne => by
    have dv := pair_row gN d (true_of 0 i0 h0) (true_of s i ne) (w := 2^j - 2^i0 - (2^(j+q*s) - 2^i)) (by
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_assoc a j, pw, pw, pw, pw, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega)
    have := Int.dvd_add dv (b.shift j s)
    rw [show (2:Int)^j - 2^i0 - (2^(j+q*s) - 2^i) + (2^(j+q*s) - 2^j) = 2^i - 2^i0 by omega] at this
    exact b.same odd p1 this
  let U : Nat → Nat → Nat := fun s r => h s (i0 + q*r)
  let v : Int → Nat := fun y => if two c (t + ((2^a : Nat):Int)*y) = true then 1 else 0
  have vper : ∀ y w : Int, v (y + ((p*p^E : Nat):Int)*w) = v y := fun y w => by
    show (if _ then 1 else 0) = _
    rw [show t + ((2^a : Nat):Int)*(y + ((p*p^E : Nat):Int)*w) = t + ((2^a : Nat):Int)*y + ((2^a*p^(E+1) : Nat):Int)*w by
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.natCast_mul, Nat.pow_succ p E, Nat.mul_comm p]; omega, two_per d.per]
  have Uv : ∀ s r, U s r = v (2^(j+q*s) - 2^(i0+q*r)) := fun s r => by
    show (if _ then 1 else 0) = (if _ then 1 else 0)
    rw [Nat.add_assoc a j, pw, pw, Int.mul_sub, ← Int.add_sub_assoc]
  have eN : p*p^E = p^(E+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  let T := sum (fun m => v (2^j - 2^i0 + p*(m:Int))) (p^E)
  -- `2^(i + q p^E)` is `2^i` modulo `p^(E+1)`
  have round : ∀ i, ∃ w : Int, (2:Int)^(i+q*p^E) = 2^i + ((p*p^E : Nat):Int)*w := fun i => by
    obtain ⟨u, hu, _⟩ := b.exact odd E
    refine ⟨((2^i*u : Nat):Int), ?_⟩
    have := congrArg (Nat.cast (R := Int)) (show 2^(i+q*p^E) = 2^i + p*p^E*(2^i*u) by rw [Nat.pow_add, hu, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, eN])
    rw [Int.natCast_add, Int.natCast_mul (p*p^E), Int.natCast_pow, Int.natCast_pow] at this; exact this
  have per : ∀ s r, U s (r+p^E) = U s r := fun s r => by
    obtain ⟨w, hw⟩ := round (i0+q*r)
    rw [Uv, Uv, Nat.mul_add, ← Nat.add_assoc, hw, ← vper (2^(j+q*s) - (2^(i0+q*r) + ((p*p^E : Nat):Int)*w)) w]
    congr 1; omega
  have cl2 : ∀ s r, ∃ m : Int, (2:Int)^(j+q*s) - 2^(i0+q*r) = 2^j - 2^i0 + p*m := fun s r => by
    obtain ⟨m, hm⟩ := b.shift j s; obtain ⟨m', hm'⟩ := b.shift i0 r
    exact ⟨m - m', by rw [Int.mul_sub]; omega⟩
  have row : ∀ s, sum (U s) (p^E) = T := fun s => by
    rw [sum_congr (Uv s)]
    refine class_sum n0 vper (cl2 s) fun r hr r' hr' dv => (b.inj odd p1 g i0 hr' hr ?_).symm
    rw [eN] at dv
    rwa [show (2:Int)^(j+q*s) - 2^(i0+q*r) - (2^(j+q*s) - 2^(i0+q*r')) = 2^(i0+q*r') - 2^(i0+q*r) by omega] at dv
  have column : ∀ r, sum (fun s => U s r) (p^E) = T := fun r => by
    rw [sum_congr (fun s => Uv s r)]
    refine class_sum n0 vper (fun s => cl2 s r) fun s hs s' hs' dv => b.inj odd p1 g j hs hs' ?_
    rw [eN] at dv
    rwa [show (2:Int)^(j+q*s) - 2^(i0+q*r) - (2^(j+q*s') - 2^(i0+q*r)) = 2^(j+q*s) - 2^(j+q*s') by omega] at dv
  have diag : ∀ l, sum (fun s => U s (s+l)) (p^E) = T := fun l => by
    rw [sum_congr (fun s => Uv s (s+l))]
    refine class_sum n0 vper (fun s => cl2 s (s+l)) fun s hs s' hs' dv => b.inj odd p1 g 0 hs hs' ?_
    rw [eN] at dv
    -- the common factor `2^j - 2^(i0 + q l)` is plus or minus a power of two
    have nd : ¬ (p:Int) ∣ 2^j - 2^(i0+q*l) := fun c' => by
      have := b.same odd p1 c'
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt jq, Nat.mod_eq_of_lt (by omega)] at this; omega
    have fac : ∀ s, (2:Int)^(j+q*s) - 2^(i0+q*(s+l)) = 2^(0+q*s) * (2^j - 2^(i0+q*l)) := fun s => by
      rw [Int.mul_sub, ← Int.pow_add, ← Int.pow_add, show 0+q*s+j = j+q*s by omega, show 0+q*s+(i0+q*l) = i0+q*(s+l) by rw [Nat.mul_add]; omega]
    rw [fac, fac, ← Int.sub_mul] at dv
    have fin : ∀ m, ((p^(E+1) : Nat):Int) ∣ ((2:Int)^(0+q*s) - 2^(0+q*s')) * 2^m → ((p^(E+1) : Nat):Int) ∣ (2:Int)^(0+q*s) - 2^(0+q*s') := fun m h => by
      have h := Int.ofNat_dvd_left.1 h
      rw [Int.natAbs_mul, show ((2:Int)^m).natAbs = 2^m by rw [Int.natAbs_pow]; rfl] at h
      exact Int.ofNat_dvd_left.2 ((Nat.Coprime.pow_left _ (coprime_two_pow odd m)).dvd_of_dvd_mul_right h)
    obtain ⟨m, hm | hm⟩ := gN _ nd
    · apply fin m
      have := Int.dvd_sub dv (Int.dvd_trans hm (Int.dvd_mul_left ((2:Int)^(0+q*s) - 2^(0+q*s')) _))
      rwa [← Int.mul_sub, show (2:Int)^j - 2^(i0+q*l) - (2^j - 2^(i0+q*l) - 2^m) = 2^m by omega] at this
    · apply fin m
      have := Int.dvd_sub (Int.dvd_trans hm (Int.dvd_mul_left ((2:Int)^(0+q*s) - 2^(0+q*s')) _)) dv
      rwa [← Int.mul_sub, show (2:Int)^j - 2^(i0+q*l) + 2^m - (2^j - 2^(i0+q*l)) = 2^m by omega] at this
  have F : ∀ s, sum (h s) (j + q*s) = sum (U s) (s+1) := fun s => sum_blocks i0j (by omega) (one s) s
  -- one round later the whole class is heard once more, so the class is even
  have even : T % 2 = 0 := by
    have f1 := far (p^E)
    have u0 : ∀ r, U (p^E) r = U 0 r := fun r => by
      obtain ⟨w, hw⟩ := round j
      rw [Uv, Uv, hw, Nat.mul_zero, Nat.add_zero, ← vper (2^j - 2^(i0+q*r)) w]; congr 1; omega
    rw [F, sum, row, u0, ← Nat.zero_add (p^E), per] at f1
    have : U 0 0 = 1 := by
      show (if _ then 1 else 0) = 1
      rw [ite_eq_left (by simpa using true_of 0 i0 h0)]
    omega
  have low := triangle on' even per row column diag
  have := sum_odd (f := fun s => sum (U s) (s+1)) (n := p^E) fun s _ => by rw [← F]; exact far s
  omega

/-- in every class of rows some row has a supporting pair at one of the cells `loc a e i` -/
theorem row_near (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (d : Word (2^a*p^(E+1)) c a) {e : Int} (h : two c e = true)
    (h' : two c (e+1) = false) {J : Nat} (hJ : a ≤ J) : ∃ k, a ≤ k ∧ k % q = J % q ∧ ∃ i, i < 2*a+1 ∧ two c (loc a e i + 2^k) = true := by
  obtain ⟨k, hk, ck, qu⟩ := quiet b odd p1 g d (e+1) hJ
  refine ⟨k, hk, ck, ?_⟩
  rcases support d hk h h' with s | ⟨bl, s⟩ | s
  · rw [qu] at s
    obtain ⟨i, l, hi⟩ := S_true s
    exact ⟨i, by omega, by unfold loc; rw [ite_eq_left l, ← hi]; congr 1; omega⟩
  · rw [d.black k _ hk bl, ← d.black a _ (Nat.le_refl a) bl] at s
    obtain ⟨i, l, hi⟩ := S_true s
    exact ⟨a+i, by omega, by unfold loc; rw [ite_eq_right (by omega), ite_eq_left (by omega), ← hi, show a + i - a = i by omega]; congr 1; omega⟩
  · exact ⟨2*a, by omega, by unfold loc; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact s⟩

/-- **Too many rows.** The rows `0` and `2^0, …, 2^(q-1)` have different supporting places among the `2a + 1` cells `loc a e i`. -/
theorem few_classes (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (d : Word (2^a*p^(E+1)) c a) {t : Int} (bt : c t = true) : q ≤ 2*a := by
  have gN := signed_lift b odd p1 g E (Nat.le_refl E)
  obtain ⟨e, h, h'⟩ := last_pair d bt
  have nd : ∀ n : Nat, ¬ (p:Int) ∣ 2^n := not_dvd_pow odd p1
  have pick : ∀ m : Nat, ∃ i, ∃ s : Int, m < q+1 → i < 2*a+1 ∧ (m = q ∧ s = 0 ∨ ∃ n : Nat, s = 2^n ∧ n % q = m) ∧
      two c (loc a e i + ((2^a : Nat):Int)*s) = true := fun m => by
    by_cases hm : m < q
    · obtain ⟨k, hk, ck, i, i1, i2⟩ := row_near b odd p1 g d h h' (J := a+m) (by omega)
      have pw : (2:Int)^k = ((2^a : Nat):Int)*2^(k-a) := by
        rw [Int.natCast_pow]; show _ = (2:Int)^a * _; rw [← Int.pow_add]; congr 1; omega
      refine ⟨i, 2^(k-a), fun _ => ⟨i1, Or.inr ⟨k-a, rfl, ?_⟩, by rw [← pw]; exact i2⟩⟩
      -- `k = a + m` modulo `q`, so `k - a = m` modulo `q`
      have dv : (p:Int) ∣ (2:Int)^k - 2^(a+m) := by
        have s1 := b.shift (k%q) (k/q); have s2 := b.shift ((a+m)%q) ((a+m)/q)
        rw [Nat.mod_add_div] at s1 s2; rw [← ck] at s2
        have := Int.dvd_sub s1 s2
        rwa [show (2:Int)^k - 2^(k%q) - (2^(a+m) - 2^(k%q)) = 2^k - 2^(a+m) by omega] at this
      rw [pw, show (2:Int)^(a+m) = ((2^a : Nat):Int)*2^m by rw [Int.pow_add, Int.natCast_pow]; rfl, ← Int.mul_sub] at dv
      rw [b.same odd p1 (dvd_row odd dv), Nat.mod_eq_of_lt hm]
    · by_cases mq : m = q
      · have b1 := two_next h
        have w : c (e+1+1) = false := by unfold two at h'; rw [b1] at h'; exact h'
        have s := d.black a _ (Nat.le_refl _) b1
        rw [w] at s
        obtain ⟨i, l, hi⟩ := S_true s
        exact ⟨i, 0, fun _ => ⟨by omega, Or.inl ⟨mq, rfl⟩, by unfold loc; rw [ite_eq_left l, Int.mul_zero, Int.add_zero]; exact hi⟩⟩
      · exact ⟨0, 0, fun c' => by omega⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
  have inj : ∀ m, m ∈ List.range (q+1) → ∀ l, l ∈ List.range (q+1) → f m = f l → m = l := by
    intro m hm l hl eq
    obtain ⟨s, hs⟩ := hf m; obtain ⟨r, hr⟩ := hf l
    obtain ⟨_, s1, s2⟩ := hs (List.mem_range.1 hm); obtain ⟨_, r1, r2⟩ := hr (List.mem_range.1 hl)
    rw [eq] at s2
    have dv := pair_row gN d s2 r2 (w := s - r) (by rw [Int.mul_sub]; omega)
    rcases s1 with ⟨rfl, rfl⟩ | ⟨n, rfl, hn⟩ <;> rcases r1 with ⟨rfl, rfl⟩ | ⟨n', rfl, hn'⟩
    · rfl
    · exact (nd n' (by have := Int.dvd_neg.2 dv; simpa using this)).elim
    · exact (nd n (by simpa using dv)).elim
    · rw [← hn, ← hn']; exact b.same odd p1 dv
  have nodup := nodup_map_of_inj f List.nodup_range inj
  have := nodup.length_le_of_subset (l₂ := List.range (2*a+1)) fun y hy => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
    obtain ⟨s, hs⟩ := hf m
    exact List.mem_range.2 (hs (List.mem_range.1 hm)).1
  simp only [List.length_map, List.length_range] at this
  omega
end

/-- **Many copies are impossible at every length.** Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, anything from cell `2` on, white left half.
Let `p > 1` be odd, let every number that `p` does not divide be a power of two or minus a power of two modulo `p`, and let none of `2^1, …, 2^(2a)` be `1`
modulo `p`. Then the center has no period `2^a p` from some step on, unless it is white at every step. The same holds for every period `2^a p^(e+1)`, if some
power of two is `1` modulo `p` but not modulo `p^2`. -/
theorem no_period_pow {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {p a e : Nat} (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p)
    (many : ∀ i, 0 < i → i ≤ 2*a → 2^i % p ≠ 1) (w : e = 0 ∨ ∃ i, 2^i % p = 1 ∧ 2^i % p^2 ≠ 1)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*p^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  white_of_words m white (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))) (fun c k d s => by
    cases bs : c s with
    | false => rfl
    | true =>
      obtain ⟨q, b⟩ := base odd p1 w
      have le := few_classes b odd p1 g (settle d rfl (by rw [Nat.pow_mod, odd]; simp)) bs
      obtain ⟨u, hu, _⟩ := b.one
      exact (many q b.pos le (by rw [hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1])).elim) hc

/-- a check that ends: enough residues, no small power that is `1` -/
def signedCheck (p : Nat) : Bool := (List.range p).all fun y => y == 0 || (List.range p).any fun j => 2^j % p == y || (2^j + y) % p == 0

theorem signed_of_check {p : Nat} (pos : 0 < p) (h : signedCheck p = true) : Signed p := fun y hy => by
  have := List.all_eq_true.1 h (y % p) (List.mem_range.2 (Nat.mod_lt _ pos))
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
  rcases this with c' | ⟨j, _, e | e⟩
  · exact (hy c').elim
  · exact ⟨j, Or.inl e⟩
  · exact ⟨j, Or.inr (by rw [Nat.add_mod, Nat.mod_mod] at e; rwa [Nat.add_mod])⟩

theorem small_powers {p a A : Nat} (ha : a ≤ A) (h : (List.range (2*A)).all (fun i => 2^(i+1) % p != 1) = true) : ∀ i, 0 < i → i ≤ 2*a → 2^i % p ≠ 1 :=
  fun i i0 hi => by
    have := List.all_eq_true.1 h (i-1) (List.mem_range.2 (by omega))
    rw [show i - 1 + 1 = i by omega] at this; simpa using this

/-! ### Examples: `2^a 19^e` (`a ≤ 8`), `2^a 47^e` (`a ≤ 11`), `2^a 101^e` (`a ≤ 49`), `2^a 103^e` (`a ≤ 25`), all with every `e ≥ 1` -/
section
variable {x : Nat → Int → Bool} {a e : Nat}

example (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (ha : a ≤ 8) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*19^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period_pow m white rfl (by decide) (signed_of_check (by decide) (by decide +kernel)) (small_powers ha (by decide +kernel)) (Or.inr ⟨18, by decide, by decide +kernel⟩) hc

example (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (ha : a ≤ 11) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*47^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period_pow m white rfl (by decide) (signed_of_check (by decide) (by decide +kernel)) (small_powers ha (by decide +kernel)) (Or.inr ⟨23, by decide, by decide +kernel⟩) hc

example (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (ha : a ≤ 49) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*101^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period_pow m white rfl (by decide) (signed_of_check (by decide) (by decide +kernel)) (small_powers ha (by decide +kernel)) (Or.inr ⟨100, by decide +kernel, by decide +kernel⟩) hc

example (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (ha : a ≤ 25) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*103^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period_pow m white rfl (by decide) (signed_of_check (by decide) (by decide +kernel)) (small_powers ha (by decide +kernel)) (Or.inr ⟨51, by decide +kernel, by decide +kernel⟩) hc
end

/-! ### The four earlier statements follow -/

/-- if `2^0, …, 2^(q-1)` and their negatives give every nonzero residue, `p ≤ 2q + 1`; without the negatives `p ≤ q + 1` -/
theorem count_residues {p K : Nat} (f : Nat → Nat) (h : ∀ y, 0 < y → y < p → ∃ i, i < K ∧ f i = y) : p ≤ K+1 := by
  have pick : ∀ y : Nat, ∃ i, y < p-1 → i < K ∧ f i = y+1 := fun y => by
    by_cases l : y < p-1
    · obtain ⟨i, hi⟩ := h (y+1) (by omega) (by omega); exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun c => (l c).elim⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice pick
  have nd := nodup_map_of_inj g (l := List.range (p-1)) List.nodup_range fun a ha b hb e => by
    have h1 := (hg a (List.mem_range.1 ha)).2; have h2 := (hg b (List.mem_range.1 hb)).2
    rw [e, h2] at h1; omega
  have := nd.length_le_of_subset (l₂ := List.range K) fun y hy => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy; exact List.mem_range.2 (hg n (List.mem_range.1 hn)).1
  simp only [List.length_map, List.length_range] at this; omega

/-- a power of two depends only on the exponent modulo `i` when `2^i = 1` modulo `p` -/
theorem pow_mod_exp {p i : Nat} (h : 2^i % p = 1) (p1 : 1 < p) (j : Nat) : 2^j % p = 2^(j%i) % p := by
  have e := Nat.div_add_mod j i
  conv => lhs; rw [← e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt p1, Nat.one_mul, Nat.mod_mod]

theorem many_generated {p a : Nat} (g : Generated p) (h : 2*a+1 < p) : ∀ i, 0 < i → i ≤ 2*a → 2^i % p ≠ 1 := fun i i0 hi one => by
  have := count_residues (p := p) (K := i) (fun j => 2^j % p) fun y y0 yp => by
    obtain ⟨j, hj⟩ := g y (by rw [Nat.mod_eq_of_lt yp]; omega)
    exact ⟨j % i, Nat.mod_lt _ i0, by show 2^(j%i) % p = y; rw [← pow_mod_exp one (by omega), hj, Nat.mod_eq_of_lt yp]⟩
  omega

theorem many_signed {p a : Nat} (g : Signed p) (h : 4*a+1 < p) : ∀ i, 0 < i → i ≤ 2*a → 2^i % p ≠ 1 := fun i i0 hi one => by
  have := count_residues (p := p) (K := 2*i) (fun j => if j < i then 2^j % p else p - 2^(j-i) % p) fun y y0 yp => by
    obtain ⟨j, hj | hj⟩ := g y (by rw [Nat.mod_eq_of_lt yp]; omega)
    · have := Nat.mod_lt j i0
      exact ⟨j % i, by omega, by show (if _ then _ else _) = y; rw [ite_eq_left this, ← pow_mod_exp one (by omega), hj, Nat.mod_eq_of_lt yp]⟩
    · have l := Nat.mod_lt j i0
      refine ⟨i + j % i, by omega, ?_⟩
      show (if _ then _ else _) = y
      rw [ite_eq_right (by omega), show i + j % i - i = j % i by omega, ← pow_mod_exp one (by omega)]
      rw [Nat.add_mod, Nat.mod_eq_of_lt yp] at hj
      have l2 := Nat.mod_lt (2^j) (show 0 < p by omega)
      obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero hj
      have : z = 1 := by
        rcases Nat.lt_or_ge z 2 with z2 | z2
        · rcases Nat.eq_zero_or_pos z with rfl | z0
          · omega
          · omega
        · have := Nat.mul_le_mul_left p z2; omega
      subst this; omega
  omega

theorem Generated.signed {p : Nat} (g : Generated p) : Signed p := fun y hy => (g y hy).imp fun _ h => Or.inl h

/-- the statement of pull request 901 -/
example {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {p a : Nat} (odd : p % 2 = 1) (g : Generated p) (many : 2*a+1 < p)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*p) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period_pow (e := 0) m white odd (by omega) g.signed (many_generated g many) (Or.inl rfl) (by simpa using hc)

/-- the statement `no_prime_power` of the first version of this file: all powers when every such number is a power of two modulo `p^2` -/
example {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {p a e : Nat} (odd : p % 2 = 1)
    (g : ∀ y, y % p ≠ 0 → ∃ j, 2^j % p^2 = y % p^2) (many : 2*a+1 < p) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*p^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false := by
  have g1 : Generated p := fun y hy => (g y hy).imp fun j hj => by
    have := congrArg (· % p) hj
    simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p p), Nat.pow_two] using this
  refine no_period_pow m white odd (by omega) g1.signed (many_generated g1 many) (Or.inr ?_) hc
  obtain ⟨j, hj⟩ := g (1+p) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega)
  have lt : 1 + p < p^2 := by have := Nat.mul_le_mul_right p (show 2 ≤ p by omega); rw [Nat.pow_two]; omega
  rw [Nat.mod_eq_of_lt lt] at hj
  refine ⟨j, ?_, by omega⟩
  have := congrArg (· % p) hj
  simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p p), Nat.pow_two, Nat.mod_eq_of_lt (show 1 < p by omega)] using this

/-- the statements `no_signed` and `no_signed_power` of the first version of this file -/
example {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {p a e : Nat} (odd : p % 2 = 1) (g : Signed p) (many : 4*a+1 < p)
    (w : e = 0 ∨ 2^(p-1) % p = 1 ∧ 2^(p-1) % p^2 ≠ 1) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*p^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period_pow m white odd (by omega) g (many_signed g many) (w.imp id fun h => ⟨_, h⟩) hc

#print axioms no_period_pow

end Ruliology.CellularAutomata.Rule30PairEcho
