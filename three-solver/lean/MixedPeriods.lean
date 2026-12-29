import Ruliology.CellularAutomata.Rule30PairEcho
/-! # Mixed periods of the machine `Three`

Draft, shared before submission. Three theorems about the center column when the left half starts white and the right half is free:
`no_prime_power`, `no_signed`, `no_signed_power`. They need the module `Rule30PairEcho` in the form that has `Word`, `loc`, `avoid`, `last_pair` and `white_of_words`.
`Three` is not Rule 30: Rule 90 acts left of cell -1. Nothing here decides whether the center column of Rule 30 repeats. -/
namespace Ruliology.CellularAutomata.Rule30PairEcho
open Rule30Jen (nodup_map_of_inj)
variable {c : Int → Bool} {k1 a p N : Nat}
/-! Mixed periods, part 1: `2^a p^e`. -/

/-- modulo `N`, every residue that `p` does not divide is a power of two -/
def GeneratedOff (p N : Nat) : Prop := ∀ y, y % p ≠ 0 → ∃ j, 2^j % N = y % N

theorem coprime_two_pow (odd : p % 2 = 1) (i : Nat) : Nat.Coprime p (2^i) :=
  Nat.Coprime.pow_right i (by rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, odd]; rfl)

theorem odd_of_dvd (odd : N % 2 = 1) (dv : p ∣ N) : p % 2 = 1 := by
  obtain ⟨q, rfl⟩ := dv
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · rw [Nat.mul_mod, h] at odd; simp at odd
  · exact h

theorem dvd_row (odd : p % 2 = 1) {n : Int} (h : (p:Int) ∣ ((2^a : Nat):Int) * n) : (p:Int) ∣ n := by
  have h := Int.ofNat_dvd_left.1 h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  exact Int.ofNat_dvd_left.2 ((coprime_two_pow odd a).dvd_of_dvd_mul_left h)

/-- the exponent can be as large as we like -/
theorem off_large (odd : N % 2 = 1) (g : GeneratedOff p N) (n y : Nat) (h : y % p ≠ 0) : ∃ j, n ≤ j ∧ 2^j % N = y % N := by
  obtain ⟨j, hj⟩ := g y h
  obtain ⟨l, hl, q, e⟩ := pow_one odd n
  refine ⟨j+l, by omega, ?_⟩
  rw [Nat.pow_add, e, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.add_mul_mod_self_left, hj]

theorem delay_off (odd : N % 2 = 1) (dp : p ∣ N) (g : GeneratedOff p N) (ha : a ≤ k1) {z : Int} (h1 : ((2^a : Nat):Int) ∣ z) (h2 : ¬ (p:Int) ∣ z) :
    ∃ j, k1 ≤ j ∧ ∃ q : Int, z = 2^j + ((2^a*N : Nat):Int)*q := by
  have n0 := Int.emod_nonneg z (show (N:Int) ≠ 0 by omega)
  have n1 : (z % N).toNat % p ≠ 0 := by
    intro c; apply h2
    have c' : (p:Int) ∣ z % N := by
      have := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero c); rwa [Int.toNat_of_nonneg n0] at this
    have := Int.dvd_add c' (Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 dp) (b := (N:Int)) (c := z / N))
    rwa [Int.emod_add_mul_ediv] at this
  obtain ⟨j, hj, e⟩ := off_large odd g k1 _ n1
  refine ⟨j, hj, ?_⟩
  have d2 : (N:Int) ∣ z - 2^j := by
    apply Int.dvd_of_emod_eq_zero
    have e' : ((2^j : Nat):Int) % N = (z % N) % N := by
      have := congrArg (Nat.cast (R := Int)) e
      rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg n0] at this; exact this
    rw [Int.emod_emod, Int.natCast_pow] at e'
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.1 e'.symm
  have d1 : ((2^a : Nat):Int) ∣ z - 2^j := Int.dvd_sub h1 (pow_dvd (by omega))
  obtain ⟨q, h⟩ := dvd_mul_of_odd odd d1 d2
  exact ⟨q, by omega⟩

/-- a pair and a black cell at places that differ by a multiple of `2^a` stand in the same row modulo `p` -/
theorem exclude_off (odd : N % 2 = 1) (dp : p ∣ N) (g : GeneratedOff p N) (ha : a ≤ k1) (d : Word (2^a*N) c k1) {x y : Int}
    (hx : c x = true) (hy : two c y = true) (h : ((2^a : Nat):Int) ∣ x - y) : (p:Int) ∣ x - y := by
  refine Classical.byContradiction fun n => ?_
  obtain ⟨j, hj, q, e⟩ := delay_off odd dp g ha h n
  have := avoid d hj hx
  rw [show x - 2^j = y + ((2^a*N : Nat):Int)*q by omega, two_per d.per, hy] at this; cases this

/-- **A free next column.** Some pair has no pair one step later in any row. Otherwise one can walk through a whole block and arrive at the
starting place, one row further. -/
theorem free_next (odd : N % 2 = 1) (dp : p ∣ N) (p1 : 1 < p) (g : GeneratedOff p N) (ha : a ≤ k1) (d : Word (2^a*N) c k1) {e0 : Int} (h0 : two c e0 = true) :
    ∃ e, two c e = true ∧ ∀ n : Int, two c (e + 1 + ((2^a : Nat):Int)*n) = false := by
  have op := odd_of_dvd odd dp
  refine Classical.byContradiction fun no => ?_
  have step : ∀ e, two c e = true → ∃ n : Int, two c (e + 1 + ((2^a : Nat):Int)*n) = true := fun e he => by
    refine Classical.byContradiction fun c' => no ⟨e, he, fun n => ?_⟩
    cases h : two c (e + 1 + ((2^a : Nat):Int)*n) with
    | false => rfl
    | true => exact (c' ⟨n, h⟩).elim
  have walk : ∀ m : Nat, ∃ n : Int, (p:Int) ∣ n ∧ two c (e0 + m + ((2^a : Nat):Int)*n) = true := by
    intro m; induction m with
    | zero => exact ⟨0, Int.dvd_zero _, by simpa using h0⟩
    | succ m ih =>
      obtain ⟨n, dn, hn⟩ := ih
      obtain ⟨n', hn'⟩ := step _ hn
      have dv := exclude_off odd dp g ha d (two_next hn) hn' ⟨-n', by rw [Int.mul_neg]; omega⟩
      rw [show e0 + m + ((2^a : Nat):Int)*n + 1 - (e0 + m + ((2^a : Nat):Int)*n + 1 + ((2^a : Nat):Int)*n') = ((2^a : Nat):Int)*(-n') by rw [Int.mul_neg]; omega] at dv
      have dv := Int.dvd_neg.1 (dvd_row op dv)
      refine ⟨n + n', Int.dvd_add dn dv, ?_⟩
      rw [← hn']; congr 1; rw [Int.mul_add]; omega
  obtain ⟨n, dn, hn⟩ := walk (2^a)
  have e1 : e0 + ((2^a : Nat):Int) + ((2^a : Nat):Int)*n - e0 = ((2^a : Nat):Int)*(n+1) := by rw [Int.mul_add]; omega
  have dv := exclude_off odd dp g ha d (two_black hn) h0 ⟨n+1, e1⟩
  rw [e1] at dv
  have := (Int.dvd_add_right dn).1 (dvd_row op dv)
  have := Int.le_of_dvd (by omega) this
  omega

/-- each of the `p` rows has a supporting pair at one of the cells `loc a e i` -/
theorem row_off (odd : N % 2 = 1) (dp : p ∣ N) (p1 : 1 < p) (g : GeneratedOff p N) (ha : a ≤ k1) (d : Word (2^a*N) c k1) {e : Int} (h : two c e = true)
    (free : ∀ n : Int, two c (e + 1 + ((2^a : Nat):Int)*n) = false) (n : Nat) (hn : n < p) :
    ∃ i, i < 2*a+1 ∧ two c (loc a e i + n * ((2^a : Nat):Int)) = true := by
  have op := odd_of_dvd odd dp
  have h' : two c (e+1) = false := by simpa using free 0
  have b1 := two_next h
  by_cases n0 : n = 0
  · subst n0
    have w : c (e+1+1) = false := by unfold two at h'; rw [b1] at h'; exact h'
    have s := d.black k1 _ (Nat.le_refl _) b1
    rw [w] at s
    obtain ⟨i, _, hi⟩ := S_true s
    by_cases l : i < a
    · refine ⟨i, by omega, ?_⟩
      unfold loc; rw [ite_eq_left l, ← hi]; congr 1; omega
    · obtain ⟨r, hr⟩ := pow_dvd (a := a) (i := i) (by omega)
      rw [hr, show e + 1 - ((2^a : Nat):Int)*r = e + 1 + ((2^a : Nat):Int)*(-r) by rw [Int.mul_neg]; omega, free] at hi; cases hi
  · have nd : ¬ (p:Int) ∣ n * ((2^a : Nat):Int) := by
      intro c'
      rw [Int.mul_comm] at c'
      have := Int.le_of_dvd (by omega) (dvd_row op c'); omega
    obtain ⟨j, hj, q, eq⟩ := delay_off odd dp g ha (Int.dvd_mul_left _ _) nd
    rw [eq]
    have mv : ∀ y : Int, two c (y + (2^j + ((2^a*N : Nat):Int)*q)) = two c (y + 2^j) := fun y => by
      rw [← Int.add_assoc, two_per d.per]
    rcases support d hj h h' with s | ⟨b, s⟩ | s
    · obtain ⟨i, _, hi⟩ := S_true s
      by_cases l : i < a
      · refine ⟨i, by omega, ?_⟩
        unfold loc; rw [ite_eq_left l, mv, ← hi]; congr 1; omega
      · obtain ⟨r, hr⟩ : ((2^a : Nat):Int) ∣ 2^j - 2^i := Int.dvd_sub (pow_dvd (by omega)) (pow_dvd (by omega))
        rw [show e + 1 + 2^j - 2^i = e + 1 + ((2^a : Nat):Int)*r by omega, free] at hi; cases hi
    · obtain ⟨i, _, hi⟩ := S_true s
      by_cases l : i < a
      · refine ⟨a+i, by omega, ?_⟩
        unfold loc; rw [ite_eq_right (by omega), ite_eq_left (by omega), mv, ← hi]; congr 1
        rw [show a + i - a = i by omega]; omega
      · exact (not_dvd_pow op p1 i (by
          have := exclude_off odd dp g ha d b hi (by rw [show e + 2 + 2^j - (e + 2 + 2^j - 2^i) = 2^i by omega]; exact pow_dvd (by omega))
          rwa [show e + 2 + 2^j - (e + 2 + 2^j - 2^i) = 2^i by omega] at this)).elim
    · refine ⟨2*a, by omega, ?_⟩
      unfold loc; rw [ite_eq_right (by omega), ite_eq_right (by omega), mv]; exact s

/-- **Too many rows.** A repeating center with a black cell and period `2^a N` has `p ≤ 2a + 1`; the odd part `N` can be much larger than `p`. -/
theorem few_rows (odd : N % 2 = 1) (dp : p ∣ N) (g : GeneratedOff p N) (ha : a ≤ k1) (d : Word (2^a*N) c k1) {t : Int} (b : c t = true) : p ≤ 2*a+1 := by
  have op := odd_of_dvd odd dp
  rcases Nat.lt_or_ge 1 p with p1 | p1
  · obtain ⟨e0, h0, _⟩ := last_pair d b
    obtain ⟨e, h, free⟩ := free_next odd dp p1 g ha d h0
    have pick : ∀ n : Nat, ∃ i, n < p → i < 2*a+1 ∧ two c (loc a e i + n * ((2^a : Nat):Int)) = true := fun n => by
      by_cases hn : n < p
      · obtain ⟨i, hi⟩ := row_off odd dp p1 g ha d h free n hn; exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun c => (hn c).elim⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
    have inj : ∀ n, n ∈ List.range p → ∀ m, m ∈ List.range p → f n = f m → n = m := by
      intro n hn m hm eq
      have hn := List.mem_range.1 hn; have hm := List.mem_range.1 hm
      have a1 := (hf n hn).2; have a2 := (hf m hm).2
      rw [eq] at a1
      have e1 : loc a e (f m) + n * ((2^a : Nat):Int) - (loc a e (f m) + m * ((2^a : Nat):Int)) = ((2^a : Nat):Int) * ((n:Int) - m) := by
        rw [Int.mul_sub, Int.mul_comm _ (n:Int), Int.mul_comm _ (m:Int)]; omega
      have dv := exclude_off odd dp g ha d (two_black a1) a2 ⟨_, e1⟩
      rw [e1] at dv
      have dv := Int.ofNat_dvd_left.1 (dvd_row op dv)
      rcases Nat.eq_zero_or_pos ((n:Int) - m).natAbs with z | z
      · omega
      · have := Nat.le_of_dvd z dv; omega
    have nd := nodup_map_of_inj f List.nodup_range inj
    have := nd.length_le_of_subset (l₂ := List.range (2*a+1)) fun y hy => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
      exact List.mem_range.2 (hf n (List.mem_range.1 hn)).1
    simpa using this
  · omega
/-! Mixed periods, part 2: if every unit modulo `p^2` is a power of two, then the same holds modulo `p^e`. -/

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

/-- a power of two that is `1` modulo `p^r` but not modulo `p^(r+1)` -/
theorem exact_one {p : Nat} (odd : p % 2 = 1) (p1 : 1 < p) (g : GeneratedOff p (p^2)) (r : Nat) :
    ∃ M u, 2^M = 1 + p^(r+1)*u ∧ u % p ≠ 0 := by
  induction r with
  | zero =>
    obtain ⟨j, hj⟩ := g (1+p) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt p1]; omega)
    have lt : 1 + p < p^2 := by
      have : 3*p ≤ p*p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.pow_two]; omega
    rw [Nat.mod_eq_of_lt lt] at hj
    have e := Nat.div_add_mod (2^j) (p^2)
    rw [hj] at e
    generalize 2^j/p^2 = w at e
    refine ⟨j, 1 + p*w, ?_, ?_⟩
    · rw [← e, Nat.zero_add, Nat.pow_one, Nat.mul_add, Nat.pow_two, Nat.mul_assoc]; omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1]; omega
  | succ r ih =>
    obtain ⟨M, u, h, hu⟩ := ih
    obtain ⟨v, hv⟩ := lift_pow odd (by omega) h
    exact ⟨M*p, u + p*v, hv, by rwa [Nat.add_mul_mod_self_left]⟩

theorem lift_all {p : Nat} (odd : p % 2 = 1) (p1 : 1 < p) (g : GeneratedOff p (p^2)) (e : Nat) : GeneratedOff p (p^(e+1)) := by
  have base : GeneratedOff p p := fun y hy => by
    obtain ⟨j, hj⟩ := g y hy
    refine ⟨j, ?_⟩
    have := congrArg (· % p) hj
    simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p p), Nat.pow_two] using this
  induction e with
  | zero => simpa using base
  | succ e ih =>
    intro y hy
    -- write `y = 2^j (1 + p^(e+1) u)^s` modulo `p^(e+2)`
    obtain ⟨j0, hj0⟩ := ih y hy
    obtain ⟨l, hl, q, el⟩ := pow_one (N := p^(e+1)) (by rw [Nat.pow_mod, odd]; simp) y
    -- a power below `y` is not needed: work with integers
    obtain ⟨M, u, hM, hu⟩ := exact_one odd p1 g e
    have two_ne : ∀ i, 2^i % p ≠ 0 := fun i c => by
      have := Nat.Coprime.eq_one_of_dvd (coprime_two_pow odd i) (Nat.dvd_of_mod_eq_zero c); omega
    have hz : ∃ z : Int, (y:Int) = 2^j0 + ((p^(e+1) : Nat):Int)*z := by
      have := congrArg (Nat.cast (R := Int)) hj0
      rw [Int.natCast_emod, Int.natCast_emod] at this
      obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 this.symm)
      exact ⟨z, by rw [← hz, Int.natCast_pow]; show (y:Int) = 2^j0 + ((y:Int) - 2^j0); omega⟩
    obtain ⟨z, hz⟩ := hz
    -- solve `2^j0 * u * s = z` modulo `p`
    have sol : ∃ s : Nat, (p:Int) ∣ z - ((2^j0*u*s : Nat):Int) := by
      by_cases z0 : (z % p).toNat % p = 0
      · refine ⟨0, ?_⟩
        have n0 := Int.emod_nonneg z (show (p:Int) ≠ 0 by omega)
        have n1 := Int.emod_lt_of_pos z (show (0:Int) < p by omega)
        rw [Nat.mod_eq_of_lt (by omega)] at z0
        simpa using Int.dvd_of_emod_eq_zero (show z % p = 0 by omega)
      · obtain ⟨i1, h1⟩ := base (2^j0*u) (fun c => by
          rcases Nat.eq_zero_or_pos (u % p) with x | _
          · exact hu x
          · have := (coprime_two_pow odd j0).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero c)
            exact hu (Nat.mod_eq_zero_of_dvd this))
        obtain ⟨l2, h2, q2, e2⟩ := pow_one odd i1
        obtain ⟨i3, h3⟩ := base _ z0
        refine ⟨2^(l2-i1)*2^i3, ?_⟩
        have k1 : (2^j0*u*(2^(l2-i1)*2^i3)) % p = (z % p).toNat % p := by
          rw [Nat.mul_mod, ← h1, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_add, show i1 + (l2-i1) = l2 by omega, e2, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
            Nat.add_mul_mod_self_left, h3]
        have k2 := congrArg (Nat.cast (R := Int)) k1
        rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)), Int.emod_emod] at k2
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 k2.symm)
    obtain ⟨s, t, ht⟩ := sol
    obtain ⟨T, B, b1, _⟩ := binom2 (p^(e+1)*u) s
    refine ⟨j0 + M*s, ?_⟩
    -- the difference is a multiple of `p^(e+2)`
    have key : ((p^(e+1+1) : Nat):Int) ∣ (y:Int) - ((2^(j0+M*s) : Nat):Int) := by
      refine ⟨t - ((2^j0*p^e*u*u*T : Nat):Int), ?_⟩
      have x1 : 2^(j0+M*s) = 2^j0 + p^(e+1)*(2^j0*u*s) + p^(e+1+1)*(2^j0*p^e*u*u*T) := by
        rw [Nat.pow_add, Nat.pow_mul, hM, b1]
        simp only [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [x1, hz, show z = (p:Int)*t + ((2^j0*u*s : Nat):Int) by omega, Int.natCast_add, Int.natCast_add, Int.natCast_mul (p^(e+1)), Int.natCast_mul (p^(e+1+1)),
        Int.mul_add, Int.mul_sub, ← Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_succ, Int.natCast_pow 2 j0]
      generalize ((p^(e+1) : Nat):Int) * ((2^j0*u*s : Nat):Int) = A
      generalize ((p^(e+1+1) : Nat):Int) * ((2^j0*p^e*u*u*T : Nat):Int) = C
      show _ - ((2:Int)^j0 + A + C) = _
      generalize ((p^(e+1).succ : Nat):Int) * t = Q
      omega
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd key)
    rw [← Int.natCast_emod, ← Int.natCast_emod] at this
    exact (Int.ofNat.inj this).symm
/-! Mixed periods, part 3: odd primes for which only the powers of two AND their negatives fill all residues. -/

/-- every nonzero residue modulo `p` is a power of two or minus a power of two -/
def Signed (p : Nat) : Prop := ∀ y, y % p ≠ 0 → ∃ j, 2^j % p = y % p ∨ (2^j + y) % p = 0

/-- either `z` or `-z` is a steady delay, up to a period -/
theorem delay_signed (odd : p % 2 = 1) (g : Signed p) (ha : a ≤ k1) {z : Int} (h1 : ((2^a : Nat):Int) ∣ z) (h2 : ¬ (p:Int) ∣ z) :
    ∃ j, k1 ≤ j ∧ ∃ q : Int, z = 2^j + ((2^a*p : Nat):Int)*q ∨ -z = 2^j + ((2^a*p : Nat):Int)*q := by
  have n0 := Int.emod_nonneg z (show (p:Int) ≠ 0 by omega)
  have n1 : (z % p).toNat % p ≠ 0 := by
    intro c; apply h2
    have := Int.emod_lt_of_pos z (show (0:Int) < p by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at c
    exact Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨j, hj⟩ := g _ n1
  obtain ⟨l, hl, q, el⟩ := pow_one odd k1
  -- `2^(j+l)` has the same residue as `2^j`
  have big : (2:Int)^(j+l) = 2^j + (p:Int)*((2^j*q : Nat):Int) := by
    have := congrArg (Nat.cast (R := Int)) (show 2^(j+l) = 2^j + p*(2^j*q) by rw [Nat.pow_add, el, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm])
    simpa using this
  have em := Int.emod_add_mul_ediv z p
  have dvd : (p:Int) ∣ z - 2^(j+l) ∨ (p:Int) ∣ -z - 2^(j+l) := by
    rcases hj with e | e
    · left
      have := congrArg (Nat.cast (R := Int)) e
      rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg n0, Int.emod_emod] at this
      have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 this.symm)
      rw [Int.natCast_pow] at this
      rw [big, ← Int.sub_sub]; exact Int.dvd_sub this (Int.dvd_mul_right _ _)
    · right
      have := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero e)
      rw [Int.natCast_add, Int.toNat_of_nonneg n0, Int.natCast_pow] at this
      obtain ⟨r, hr⟩ := this
      refine ⟨-r - ((2^j*q : Nat):Int) - z/p, ?_⟩
      rw [big, Int.mul_sub, Int.mul_sub, Int.mul_neg, ← hr]; show -z - ((2:Int)^j + _) = -((2:Int)^j + _) - _ - _; omega
  have d1 : ∀ w : Int, ((2^a : Nat):Int) ∣ w → ((2^a : Nat):Int) ∣ w - 2^(j+l) := fun w h => Int.dvd_sub h (pow_dvd (by omega))
  rcases dvd with d2 | d2
  · obtain ⟨q, h⟩ := dvd_mul_of_odd odd (d1 _ h1) d2
    exact ⟨j+l, by omega, q, Or.inl (by omega)⟩
  · obtain ⟨q, h⟩ := dvd_mul_of_odd odd (d1 _ (Int.dvd_neg.2 h1)) d2
    exact ⟨j+l, by omega, q, Or.inr (by omega)⟩

/-- two pairs at places that differ by a multiple of `2^a` are the same pair of the word -/
theorem one_pair (odd : p % 2 = 1) (g : Signed p) (ha : a ≤ k1) (d : Word (2^a*p) c k1) {x y : Int}
    (hx : two c x = true) (hy : two c y = true) (h : ((2^a : Nat):Int) ∣ x - y) : (p:Int) ∣ x - y := by
  refine Classical.byContradiction fun n => ?_
  obtain ⟨j, hj, q, e | e⟩ := delay_signed odd g ha h n
  · have := avoid d hj (two_black hx)
    rw [show x - 2^j = y + ((2^a*p : Nat):Int)*q by omega, two_per d.per, hy] at this; cases this
  · have := avoid d hj (two_black hy)
    rw [show y - 2^j = x + ((2^a*p : Nat):Int)*q by omega, two_per d.per, hx] at this; cases this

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

theorem S_same {f : Int → Bool} {t : Int} {k : Nat} : ∀ l, (∀ i, k ≤ i → i < k + l → f (t - 2^i) = false) → S f (k+l) t = S f k t := by
  intro l; induction l with
  | zero => intro _; rfl
  | succ l ih => intro h; rw [← Nat.add_assoc, S, ih (fun i a b => h i a (by omega)), h (k+l) (by omega) (by omega)]; simp

/-- one more pair in the window flips the sum -/
theorem S_flip {f : Int → Bool} {t : Int} {k i l : Nat} (h1 : k ≤ i) (h2 : i < k + l) (one : f (t - 2^i) = true)
    (z : ∀ j, k ≤ j → j < k + l → j ≠ i → f (t - 2^j) = false) : S f (k+l) t = !S f k t := by
  have e1 := S_same (f := f) (t := t) (k := k) (i - k) (fun j a b => z j a (by omega) (by omega))
  have e2 := S_same (f := f) (t := t) (k := i+1) (k + l - (i+1)) (fun j a b => z j (by omega) (by omega) (by omega))
  rw [show k + (i-k) = i by omega] at e1
  rw [show i + 1 + (k + l - (i+1)) = k + l by omega] at e2
  rw [e2, S, e1, one]; cases S f k t <;> rfl

/-- **Two levels.** If a row hears a pair from a far delay at one level, then one round of the powers of two later it hears nothing from far. -/
theorem other_level (odd : p % 2 = 1) (g : Signed p) (ha : a ≤ k1) (d : Word (2^a*p) c k1) {L : Nat} (hL : 0 < L) (h1 : 2^L % p = 1 % p)
    (least : ∀ i, 0 < i → i < L → 2^i % p ≠ 1 % p) {k i : Nat} (hk : k1 ≤ k) (hi : a ≤ i) {x : Int} (h : two c (x - 2^i) = true) :
    S (two c) (k+L) x = !S (two c) k x := by
  have op1 : 1 % p ≤ 2^L := Nat.le_trans (Nat.mod_le _ _) (Nat.pow_pos (by decide))
  -- moving `i` by a multiple of `L` stays at the same cell of the word
  have shift : ∀ i, a ≤ i → two c (x - 2^(i+L)) = two c (x - 2^i) := by
    intro i hi
    have e1 := Nat.div_add_mod (2^L) p; have e2 := Nat.div_add_mod 1 p
    have dv : ((2^a*p : Nat):Int) ∣ (2:Int)^i - 2^(i+L) := by
      refine dvd_mul_of_odd odd (Int.dvd_sub (pow_dvd hi) (pow_dvd (by omega))) ?_
      have := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (show ((1:Nat):Int) % p = ((2^L : Nat):Int) % p by rw [← Int.natCast_emod, ← Int.natCast_emod, h1])
      have := Int.dvd_trans (Int.dvd_of_emod_eq_zero this) (Int.dvd_mul_left ((2:Int)^i) _)
      rw [Int.mul_sub, Int.natCast_pow, show ((1:Nat):Int) = 1 by rfl, Int.mul_one] at this
      rw [Int.pow_add]; exact this
    obtain ⟨q, hq⟩ := dv
    rw [show x - 2^(i+L) = x - 2^i + ((2^a*p : Nat):Int)*q by omega, two_per d.per]
  have up : ∀ n, two c (x - 2^(i+L*n)) = true := by
    intro n; induction n with
    | zero => simpa using h
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, shift _ (by omega)]; exact ih
  have down : ∀ n m, a ≤ m → two c (x - 2^(m+L*n)) = true → two c (x - 2^m) = true := by
    intro n; induction n with
    | zero => intro m _ h; simpa using h
    | succ n ih => intro m hm h; rw [Nat.mul_succ, ← Nat.add_assoc, shift _ (by omega)] at h; exact ih m hm h
  -- the representative of `i` in the window `[k, k+L)`
  obtain ⟨m, m1, m2, hm⟩ : ∃ m, k ≤ m ∧ m < k + L ∧ two c (x - 2^m) = true := by
    have big : k ≤ i + L*k := Nat.le_trans (Nat.le_mul_of_pos_left k hL) (Nat.le_add_left _ _)
    have e := Nat.div_add_mod (i + L*k - k) L
    have lt := Nat.mod_lt (i + L*k - k) hL
    refine ⟨k + (i + L*k - k) % L, by omega, by omega, down ((i + L*k - k)/L) _ (by omega) ?_⟩
    rw [show k + (i + L*k - k) % L + L*((i + L*k - k)/L) = i + L*k by omega]; exact up k
  refine S_flip m1 m2 hm fun j j1 j2 ne => ?_
  cases h' : two c (x - 2^j) with
  | false => rfl
  | true =>
    exfalso
    -- two exponents in one window with the same residue
    have clash : ∀ u v, a ≤ u → u < v → v < u + L → two c (x - 2^u) = true → two c (x - 2^v) = true → False := by
      intro u v hu uv vl tu tv
      have dv := one_pair odd g ha d tu tv (by rw [show x - 2^u - (x - 2^v) = 2^v - 2^u by omega]; exact Int.dvd_sub (pow_dvd (by omega)) (pow_dvd hu))
      rw [show x - 2^u - (x - 2^v) = 2^v - 2^u by omega] at dv
      apply least (v-u) (by omega) (by omega)
      have dv' : p ∣ 2^u * (2^(v-u) - 1) := by
        rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, show u + (v-u) = v by omega]
        have le : 2^u ≤ 2^v := Nat.pow_le_pow_right (by decide) (by omega)
        rw [← Int.natCast_dvd_natCast, Int.natCast_sub le, Int.natCast_pow, Int.natCast_pow]; exact dv
      obtain ⟨q, hq⟩ := (coprime_two_pow odd u).dvd_of_dvd_mul_left dv'
      have pos : 0 < 2^(v-u) := Nat.pow_pos (by decide)
      rw [show 2^(v-u) = 1 + p*q by omega, Nat.add_mul_mod_self_left]
    rcases Nat.lt_or_ge j m with l | l
    · exact clash j m (by omega) l (by omega) h' hm
    · exact clash m j (by omega) (by omega) (by omega) hm h'

/-- the row at a steady delay has a supporting pair at one of the cells `loc a e i` -/
theorem row_signed (odd : p % 2 = 1) (g : Signed p) (ha : a ≤ k1) (d : Word (2^a*p) c k1) {e : Int} (h : two c e = true)
    (h' : two c (e+1) = false) {j : Nat} (hj : k1 ≤ j) : ∃ i, i < 2*a+1 ∧ two c (loc a e i + 2^j) = true := by
  -- cases two and three of `support` give a place near the row at every level
  have near : ∀ k, k1 ≤ k → two c = two c → (∃ q : Int, (2:Int)^k = 2^j + ((2^a*p : Nat):Int)*q) →
      (c (e+2+2^k) = true ∧ S (two c) k (e+2+2^k) = true) ∨ two c (e+2+2^k) = true → ∃ i, i < 2*a+1 ∧ two c (loc a e i + 2^j) = true := by
    rintro k hk _ ⟨q, eq⟩ (⟨b, s⟩ | s)
    · obtain ⟨i, _, hi⟩ := S_true s
      by_cases l : i < a
      · refine ⟨a+i, by omega, ?_⟩
        unfold loc; rw [ite_eq_right (by omega), ite_eq_left (by omega), ← hi, show a + i - a = i by omega, ← two_per d.per _ q]; congr 1; omega
      · exfalso
        -- a far pair cannot be heard on a black cell
        obtain ⟨n, hn, q', e'⟩ := pow_one odd k1
        have sh : two c (e + 2 + 2^k - 2^(i+n)) = two c (e + 2 + 2^k - 2^i) := by
          have : (2:Int)^(i+n) = 2^i + ((2^a*p : Nat):Int)*((2^(i-a)*q' : Nat):Int) := by
            have := congrArg (Nat.cast (R := Int)) (show 2^(i+n) = 2^i + 2^a*p*(2^(i-a)*q') by
              rw [Nat.pow_add, e', Nat.mul_add, Nat.mul_one, Nat.mul_mul_mul_comm, ← Nat.pow_add, show a + (i-a) = i by omega])
            rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at this; exact this
          rw [this, ← two_per d.per (e + 2 + 2^k - 2^i) (-((2^(i-a)*q' : Nat):Int))]; congr 1; rw [Int.mul_neg]; omega
        have := avoid d (k := i+n) (by omega) b
        rw [sh, hi] at this; cases this
    · refine ⟨2*a, by omega, ?_⟩
      unfold loc; rw [ite_eq_right (by omega), ite_eq_right (by omega), ← s, ← two_per d.per _ q]; congr 1; omega
  rcases support d hj h h' with s | s
  · by_cases low : ∃ i, i < a ∧ two c (e + 1 + 2^j - 2^i) = true
    · obtain ⟨i, l, hi⟩ := low
      refine ⟨i, by omega, ?_⟩
      unfold loc; rw [ite_eq_left l, ← hi]; congr 1; omega
    · obtain ⟨i, _, hi⟩ := S_true s
      obtain ⟨L, hL, l1, least⟩ := order odd
      have fl := other_level odd g ha d hL l1 least hj (i := i) (Nat.le_of_not_lt fun l => low ⟨i, l, hi⟩) hi
      rw [s] at fl
      have eq : ∃ q : Int, (2:Int)^(j+L) = 2^j + ((2^a*p : Nat):Int)*q := by
        have dv : ((2^a*p : Nat):Int) ∣ (2:Int)^(j+L) - 2^j := by
          refine dvd_mul_of_odd odd (Int.dvd_sub (pow_dvd (by omega)) (pow_dvd (by omega))) ?_
          have := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (show ((2^L : Nat):Int) % p = ((1:Nat):Int) % p by rw [← Int.natCast_emod, ← Int.natCast_emod, l1])
          have := Int.dvd_trans (Int.dvd_of_emod_eq_zero this) (Int.dvd_mul_left ((2:Int)^j) _)
          rw [Int.mul_sub, Int.natCast_pow, show ((1:Nat):Int) = 1 by rfl, Int.mul_one] at this
          rw [Int.pow_add]; exact this
        obtain ⟨q, hq⟩ := dv; exact ⟨q, by omega⟩
      rcases support d (k := j+L) (by omega) h h' with s2 | s2
      · obtain ⟨q, eq⟩ := eq
        rw [eq, ← Int.add_assoc, S_per d.per, fl] at s2; cases s2
      · exact near (j+L) (by omega) rfl eq s2
  · exact near j hj rfl ⟨0, by simp⟩ s

/-- **Too many rows, second kind.** `p ≤ 4a + 1`. -/
theorem few_signed (odd : p % 2 = 1) (g : Signed p) (ha : a ≤ k1) (d : Word (2^a*p) c k1) {t : Int} (b : c t = true) : p ≤ 4*a+1 := by
  rcases Nat.lt_or_ge 1 p with p1 | p1
  · obtain ⟨e, h, h'⟩ := last_pair d b
    -- row `0`, then for every `n ≤ (p-1)/2` one of the rows `n`, `-n`
    have pick : ∀ n : Nat, ∃ i, ∃ s : Int, n < (p+1)/2 → i < 2*a+1 ∧ (s = n ∨ s = -n) ∧ two c (loc a e i + ((2^a : Nat):Int)*s) = true := fun n => by
      by_cases hn : n < (p+1)/2
      · by_cases n0 : n = 0
        · subst n0
          have b1 := two_next h
          have w : c (e+1+1) = false := by unfold two at h'; rw [b1] at h'; exact h'
          have s := d.black k1 _ (Nat.le_refl _) b1
          rw [w] at s
          obtain ⟨L, hL, l1, least⟩ := order odd
          by_cases low : ∃ i, i < a ∧ two c (e + 1 - 2^i) = true
          · obtain ⟨i, l, hi⟩ := low
            exact ⟨i, 0, fun _ => ⟨by omega, Or.inl rfl, by unfold loc; rw [ite_eq_left l, Int.mul_zero, Int.add_zero]; exact hi⟩⟩
          · obtain ⟨i, _, hi⟩ := S_true s
            have fl := other_level odd g ha d hL l1 least (Nat.le_refl k1) (i := i) (Nat.le_of_not_lt fun l => low ⟨i, l, hi⟩) hi
            have s2 := d.black (k1+L) _ (by omega) b1
            rw [fl, s, w] at s2; cases s2
        · have nd : ¬ (p:Int) ∣ ((2^a : Nat):Int)*n := fun c' => by
            have := Int.le_of_dvd (by omega) (dvd_row odd c'); omega
          obtain ⟨j, hj, q, e1 | e1⟩ := delay_signed odd g ha (Int.dvd_mul_right _ _) nd
          · obtain ⟨i, i1, i2⟩ := row_signed odd g ha d h h' hj
            exact ⟨i, n, fun _ => ⟨i1, Or.inl rfl, by rw [e1, ← Int.add_assoc, two_per d.per]; exact i2⟩⟩
          · obtain ⟨i, i1, i2⟩ := row_signed odd g ha d h h' hj
            exact ⟨i, -n, fun _ => ⟨i1, Or.inr rfl, by rw [Int.mul_neg, e1, ← Int.add_assoc, two_per d.per]; exact i2⟩⟩
      · exact ⟨0, 0, fun c => (hn c).elim⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
    have inj : ∀ n, n ∈ List.range ((p+1)/2) → ∀ m, m ∈ List.range ((p+1)/2) → f n = f m → n = m := by
      intro n hn m hm eq
      have hn := List.mem_range.1 hn; have hm := List.mem_range.1 hm
      obtain ⟨s, hs⟩ := hf n; obtain ⟨r, hr⟩ := hf m
      obtain ⟨_, s1, s2⟩ := hs hn; obtain ⟨_, r1, r2⟩ := hr hm
      rw [eq] at s2
      have e1 : loc a e (f m) + ((2^a : Nat):Int)*s - (loc a e (f m) + ((2^a : Nat):Int)*r) = ((2^a : Nat):Int) * (s - r) := by rw [Int.mul_sub]; omega
      have dv := one_pair odd g ha d s2 r2 ⟨_, e1⟩
      rw [e1] at dv
      have dv := Int.ofNat_dvd_left.1 (dvd_row odd dv)
      rcases Nat.eq_zero_or_pos (s - r).natAbs with z | z
      · omega
      · have := Nat.le_of_dvd z dv; omega
    have nd := nodup_map_of_inj f List.nodup_range inj
    have := nd.length_le_of_subset (l₂ := List.range (2*a+1)) fun y hy => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
      obtain ⟨s, hs⟩ := hf n
      exact List.mem_range.2 (hs (List.mem_range.1 hn)).1
    simp only [List.length_map, List.length_range] at this
    omega
  · omega
/-! Mixed periods, part 4: the machine `Three`. -/

/-- **No period `2^a p^e`.** Let `p` be odd and let every number that `p` does not divide be a power of two modulo `p^2`. Then for every `e ≥ 1` and
`p > 2a + 1` the center has no period `2^a p^e` from some step on, unless it is white at every step. -/
theorem no_prime_power {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {p a : Nat} (odd : p % 2 = 1) (g : GeneratedOff p (p^2))
    (many : 2*a+1 < p) (e : Nat) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*p^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  white_of_words m white (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))) (fun c k d s => by
    cases b : c s with
    | false => rfl
    | true =>
      -- a word is steady from any later level on
      have d' : Word (2^a*p^(e+1)) c (k+a) := ⟨d.pos, d.per, fun k' z h => d.black k' z (by omega), fun k' z h => d.mono k' z (by omega)⟩
      have := few_rows (by rw [Nat.pow_mod, odd]; simp) (Nat.dvd_of_pow_dvd (Nat.le_refl 1) (by rw [Nat.pow_one, Nat.pow_succ]; exact Nat.dvd_mul_left _ _))
        (lift_all odd (by omega) g e) (by omega) d' b
      omega) hc

/-- **No period `2^a p`, more odd parts.** Let every nonzero residue modulo the odd number `p` be a power of two or minus a power of two, and let `p > 4a + 1`. -/
theorem no_signed {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {p a : Nat} (odd : p % 2 = 1) (g : Signed p)
    (many : 4*a+1 < p) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*p) 0 = x t 0) : ∀ t, x t 0 = false :=
  white_of_words m white (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) (fun c k d s => by
    cases b : c s with
    | false => rfl
    | true =>
      have d' : Word (2^a*p) c (k+a) := ⟨d.pos, d.per, fun k' z h => d.black k' z (by omega), fun k' z h => d.mono k' z (by omega)⟩
      have := few_signed odd g (by omega) d' b
      omega) hc

theorem off_of_check {p N : Nat} (dv : p ∣ N) (pos : 0 < N) (h : ∀ y, y < N → y % p ≠ 0 → ∃ j, j < N ∧ 2^j % N = y) : GeneratedOff p N := fun y hy => by
  obtain ⟨j, _, hj⟩ := h (y % N) (Nat.mod_lt _ pos) (by rwa [Nat.mod_mod_of_dvd _ dv])
  exact ⟨j, hj⟩
/-! Mixed periods, part 5: concrete odd parts. -/
theorem off19 : GeneratedOff 19 (19^2) := off_of_check (by decide) (by decide) (by decide +kernel)
def signedCheck (p : Nat) : Bool := (List.range p).all fun y => y == 0 || (List.range p).any fun j => 2^j % p == y || (2^j + y) % p == 0
theorem signed_of_check {p : Nat} (pos : 0 < p) (h : signedCheck p = true) : Signed p := fun y hy => by
  have := List.all_eq_true.1 h (y % p) (List.mem_range.2 (Nat.mod_lt _ pos))
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
  rcases this with c' | ⟨j, _, e | e⟩
  · exact (hy c').elim
  · exact ⟨j, Or.inl e⟩
  · exact ⟨j, Or.inr (by rw [Nat.add_mod, Nat.mod_mod] at e; rwa [Nat.add_mod])⟩
theorem signed47 : Signed 47 := signed_of_check (by decide) (by decide +kernel)
theorem signed103 : Signed 103 := signed_of_check (by decide) (by decide +kernel)

example {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {a : Nat} (ha : a ≤ 8) (e : Nat)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*19^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false := no_prime_power m white (by decide) off19 (by omega) e hc
example {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {a : Nat} (ha : a ≤ 11)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*47) 0 = x t 0) : ∀ t, x t 0 = false := no_signed m white (by decide) signed47 (by omega) hc
example {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {a : Nat} (ha : a ≤ 25)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*103) 0 = x t 0) : ∀ t, x t 0 = false := no_signed m white (by decide) signed103 (by omega) hc
#print axioms no_prime_power
#print axioms no_signed
#print axioms off19
#print axioms signed103
/-! Mixed periods, part 6: powers of `p`, when the powers of two and their negatives fill the residues modulo `p`. -/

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

/-- the shortest `q` with `2^q = 1` modulo `p`, and `2^q ≠ 1` modulo `p^2` -/
structure Base (p q : Nat) : Prop where
  pos : 0 < q
  one : ∃ u, 2^q = 1 + p*u ∧ u % p ≠ 0
  least : ∀ i, 2^i % p = 1 → i % q = 0

theorem base (odd : p % 2 = 1) (p1 : 1 < p) (f : 2^(p-1) % p = 1) (w : 2^(p-1) % p^2 ≠ 1) : ∃ q, Base p q := by
  obtain ⟨q, q0, h1, least⟩ := order odd
  rw [Nat.mod_eq_of_lt p1] at h1 least
  have lst : ∀ i, 2^i % p = 1 → i % q = 0 := fun i hi => by
    refine Classical.byContradiction fun ne => least (i % q) (by omega) (Nat.mod_lt _ q0) ?_
    have e := Nat.div_add_mod i q
    have : 2^i % p = 2^(i%q) % p := by
      conv => lhs; rw [← e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, h1, Nat.one_pow, Nat.mod_eq_of_lt p1, Nat.one_mul, Nat.mod_mod]
    rw [← this, hi]
  refine ⟨q, q0, ⟨2^q/p, ?_, fun c' => w ?_⟩, lst⟩
  · have := Nat.div_add_mod (2^q) p; omega
  · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero c'
    have e := Nat.div_add_mod (2^q) p
    rw [h1, hu, ← Nat.mul_assoc, ← Nat.pow_two] at e
    obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero (lst _ f)
    have big : 1 < p^2 := by rw [Nat.pow_two]; exact Nat.lt_of_lt_of_le p1 (Nat.le_mul_of_pos_left p (by omega))
    rw [hd, Nat.pow_mul, ← e, Nat.pow_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt big, Nat.one_pow, Nat.mod_eq_of_lt big]

/-- `2^(q p^r)` is `1` modulo `p^(r+1)` and no further -/
theorem Base.exact {q : Nat} (b : Base p q) (odd : p % 2 = 1) (r : Nat) : ∃ u, 2^(q*p^r) = 1 + p^(r+1)*u ∧ u % p ≠ 0 := by
  induction r with
  | zero => simpa using b.one
  | succ r ih =>
    obtain ⟨u, h, hu⟩ := ih
    obtain ⟨v, hv⟩ := lift_pow odd (by omega) h
    exact ⟨u + p*v, by rw [Nat.pow_succ, ← Nat.mul_assoc, hv], by rwa [Nat.add_mul_mod_self_left]⟩

/-- the powers `2^(q r)`, `r < p^e`, are different modulo `p^(e+1)` -/
theorem Base.order {q : Nat} (b : Base p q) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (e : Nat) :
    ∀ r, p^(e+1) ∣ 2^(q*r) - 1 → p^e ∣ r := by
  induction e with
  | zero => intro r _; simp
  | succ e ih =>
    intro r h
    obtain ⟨r', rfl⟩ := ih r (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) h)
    obtain ⟨u, hu, un⟩ := b.exact odd e
    obtain ⟨T, B, h1, _⟩ := binom2 (p^(e+1)*u) r'
    rw [← Nat.mul_assoc, Nat.pow_mul, hu, h1] at h
    have e1 : 1 + r'*(p^(e+1)*u) + p^(e+1)*u*(p^(e+1)*u)*T - 1 = p^(e+1)*(r'*u + p*(p^e*u*u*T)) := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
      simp only [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [e1, Nat.pow_succ p (e+1)] at h
    have h2 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h
    have h3 := dvd_cancel odd p1 g un ((Nat.dvd_add_left (Nat.dvd_mul_right _ _)).1 h2)
    rw [Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ h3

/-- modulo `N`, every number that `p` does not divide is a power of two or minus a power of two; here for integers -/
def SignedOff (p N : Nat) : Prop := ∀ z : Int, ¬ (p:Int) ∣ z → ∃ j, (N:Int) ∣ z - 2^j ∨ (N:Int) ∣ z + 2^j

theorem signed_lift {q : Nat} (b : Base p q) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (e : Nat) : SignedOff p (p^(e+1)) := by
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
      have un' : (2^j*u) % p ≠ 0 := fun c' => un (Nat.mod_eq_zero_of_dvd ((coprime_two_pow odd j).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero c')))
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
    obtain ⟨j, h | h⟩ := ih z hz
    · obtain ⟨j', h'⟩ := up z j h; exact ⟨j', Or.inl h'⟩
    · obtain ⟨j', h'⟩ := up (-z) j (by rw [show -z - 2^j = -(z + 2^j) by omega]; exact Int.dvd_neg.2 h)
      exact ⟨j', Or.inr (by rw [show z + 2^j' = -(-z - 2^j') by omega]; exact Int.dvd_neg.2 h')⟩
/-! Mixed periods, part 7: sums over a residue class and over a triangle. -/
open Rule30NinetyWest (sum sum_add sum_congr perm_map)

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
/-! Mixed periods, part 8: periods `2^a p^e` for the second kind of prime. -/

/-- the rules of a repeating center hold from level `a` on (`2^a` divides the period, the rest is odd): two rounds of far delays cancel -/
theorem early (odd : N % 2 = 1) (d : Word (2^a*N) c k1) : Word (2^a*N) c a := by
  obtain ⟨L, hL, q, e⟩ := pow_one odd 1
  have shift : ∀ i, a ≤ i → ∀ x, two c (x - 2^(i+L)) = two c (x - 2^i) := fun i hi x => by
    have : (2:Int)^(i+L) = 2^i + ((2^a*N : Nat):Int)*((2^(i-a)*q : Nat):Int) := by
      have := congrArg (Nat.cast (R := Int)) (show 2^(i+L) = 2^i + 2^a*N*(2^(i-a)*q) by
        rw [Nat.pow_add, e, Nat.mul_add, Nat.mul_one, Nat.mul_mul_mul_comm, ← Nat.pow_add, show a + (i-a) = i by omega])
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at this; exact this
    rw [this, ← two_per d.per (x - 2^i) (-((2^(i-a)*q : Nat):Int))]; congr 1; rw [Int.mul_neg]; omega
  have step : ∀ k, a ≤ k → ∀ x l, xor (S (two c) (k+L+l) x) (S (two c) (k+l) x) = xor (S (two c) (k+L) x) (S (two c) k x) := fun k hk x l => by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, S, S, show k+L+l = k+l+L by omega, shift (k+l) (by omega), ← ih, show k+L+l = k+l+L by omega]
      cases S (two c) (k+l+L) x <;> cases S (two c) (k+l) x <;> cases two c (x - 2^(k+l)) <;> rfl
  have two_rounds : ∀ k, a ≤ k → ∀ x, S (two c) (k+(L+L)) x = S (two c) k x := fun k hk x => by
    have := step k hk x L
    rw [← Nat.add_assoc]; revert this
    cases S (two c) (k+L+L) x <;> cases S (two c) (k+L) x <;> cases S (two c) k x <;> simp
  have many : ∀ m k, a ≤ k → ∀ x, S (two c) (k+(L+L)*m) x = S (two c) k x := fun m => by
    induction m with
    | zero => intro k _ x; rfl
    | succ m ih => intro k hk x; rw [Nat.mul_succ, ← Nat.add_assoc, two_rounds _ (by omega), ih k hk]
  have big : ∀ k, k1 ≤ k + (L+L)*k1 := fun k => by have := Nat.le_mul_of_pos_left k1 (show 0 < L+L by omega); omega
  refine ⟨d.pos, d.per, fun k x hk b => ?_, fun k x hk b b' r => ?_⟩
  · rw [← many k1 k hk]; exact d.black _ x (big k) b
  · rw [← many k1 k hk] at r ⊢; exact d.mono _ x (big k) b b' r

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
variable {q : Nat}

theorem Base.class (b : Base p q) (s : Nat) : ∃ m : Nat, 2^(q*s) = 1 + p*m := by
  obtain ⟨u, hu, _⟩ := b.one
  obtain ⟨T, _, h, _⟩ := binom2 (p*u) s
  refine ⟨s*u + u*(p*u)*T, ?_⟩
  rw [Nat.pow_mul, hu, h]; simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]

/-- a shift of the exponent by a multiple of `q` keeps the class modulo `p` -/
theorem Base.shift (b : Base p q) (i s : Nat) : (p:Int) ∣ (2:Int)^(i+q*s) - 2^i := by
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

theorem Base.same (b : Base p q) (odd : p % 2 = 1) (p1 : 1 < p) {i j : Nat} (h : (p:Int) ∣ (2:Int)^i - 2^j) : i % q = j % q := by
  have main : ∀ i k, (p:Int) ∣ (2:Int)^(i+k) - 2^i → (i+k) % q = i % q := fun i k h => by
    obtain ⟨w, hw⟩ := dvd_pow_sub h (coprime_two_pow odd i)
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (b.least k (by rw [show 2^k = 1 + p*w by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1]))
    rw [hm, Nat.add_mul_mod_self_left]
  rcases Nat.le_total j i with l | l
  · have := main j (i-j) (by rwa [show j + (i-j) = i by omega]); rwa [show j + (i-j) = i by omega] at this
  · have := main i (j-i) (by rw [show i + (j-i) = j by omega, show (2:Int)^j - 2^i = -(2^i - 2^j) by omega]; exact Int.dvd_neg.2 h)
    rw [show i + (j-i) = j by omega] at this; exact this.symm

/-- the powers `2^(i + q r)`, `r < p^e`, are different modulo `p^(e+1)` -/
theorem Base.inj (b : Base p q) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (e i : Nat) {r s : Nat} (hr : r < p^e) (hs : s < p^e)
    (h : ((p^(e+1) : Nat):Int) ∣ (2:Int)^(i+q*r) - 2^(i+q*s)) : r = s := by
  have cop : ∀ m, Nat.Coprime (p^(e+1)) (2^m) := fun m => Nat.Coprime.pow_left _ (coprime_two_pow odd m)
  have main : ∀ r k, r + k < p^e → ((p^(e+1) : Nat):Int) ∣ (2:Int)^(i+q*(r+k)) - 2^(i+q*r) → k = 0 := fun r k lt h => by
    have := b.order odd p1 g e k (dvd_pow_sub (i := i+q*r) (by rwa [Nat.mul_add, ← Nat.add_assoc] at h) (cop _))
    rcases Nat.eq_zero_or_pos k with z | z
    · exact z
    · have := Nat.le_of_dvd z this; omega
  rcases Nat.le_total s r with l | l
  · have := main s (r-s) (by omega) (by rwa [show s + (r-s) = r by omega]); omega
  · have := main r (s-r) (by omega) (by
      rw [show r + (s-r) = s by omega, show (2:Int)^(i+q*s) - 2^(i+q*r) = -(2^(i+q*r) - 2^(i+q*s)) by omega]; exact Int.dvd_neg.2 h)
    omega

/-- **A quiet level.** In every class of rows some row hears nothing from far: at the place `t + 2^k` the sum over all delays below `2^k` is the sum over the near ones. -/
theorem quiet (b : Base p q) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (e : Nat) (d : Word (2^a*p^(e+1)) c a) (t : Int) {J : Nat} (hJ : a ≤ J) :
    ∃ k, a ≤ k ∧ k % q = J % q ∧ S (two c) k (t + 2^k) = S (two c) a (t + 2^k) := by
  refine Classical.byContradiction fun no => ?_
  have on : p^(e+1) % 2 = 1 := by rw [Nat.pow_mod, odd]; simp
  have on' : p^e % 2 = 1 := by rw [Nat.pow_mod, odd]; simp
  have n0 : 0 < p^e := Nat.pow_pos (by omega)
  have gN := signed_lift b odd p1 g e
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
  have vper : ∀ y w : Int, v (y + ((p*p^e : Nat):Int)*w) = v y := fun y w => by
    show (if _ then 1 else 0) = _
    rw [show t + ((2^a : Nat):Int)*(y + ((p*p^e : Nat):Int)*w) = t + ((2^a : Nat):Int)*y + ((2^a*p^(e+1) : Nat):Int)*w by
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.natCast_mul, Nat.pow_succ p e, Nat.mul_comm p]; omega, two_per d.per]
  have Uv : ∀ s r, U s r = v (2^(j+q*s) - 2^(i0+q*r)) := fun s r => by
    show (if _ then 1 else 0) = (if _ then 1 else 0)
    rw [Nat.add_assoc a j, pw, pw, Int.mul_sub, ← Int.add_sub_assoc]
  have eN : p*p^e = p^(e+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  let T := sum (fun m => v (2^j - 2^i0 + p*(m:Int))) (p^e)
  -- `2^(i + q p^e)` is `2^i` modulo `p^(e+1)`
  have round : ∀ i, ∃ w : Int, (2:Int)^(i+q*p^e) = 2^i + ((p*p^e : Nat):Int)*w := fun i => by
    obtain ⟨u, hu, _⟩ := b.exact odd e
    refine ⟨((2^i*u : Nat):Int), ?_⟩
    have := congrArg (Nat.cast (R := Int)) (show 2^(i+q*p^e) = 2^i + p*p^e*(2^i*u) by rw [Nat.pow_add, hu, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, eN])
    rw [Int.natCast_add, Int.natCast_mul (p*p^e), Int.natCast_pow, Int.natCast_pow] at this; exact this
  have per : ∀ s r, U s (r+p^e) = U s r := fun s r => by
    obtain ⟨w, hw⟩ := round (i0+q*r)
    rw [Uv, Uv, Nat.mul_add, ← Nat.add_assoc, hw, ← vper (2^(j+q*s) - (2^(i0+q*r) + ((p*p^e : Nat):Int)*w)) w]
    congr 1; omega
  have cl2 : ∀ s r, ∃ m : Int, (2:Int)^(j+q*s) - 2^(i0+q*r) = 2^j - 2^i0 + p*m := fun s r => by
    obtain ⟨m, hm⟩ := b.shift j s; obtain ⟨m', hm'⟩ := b.shift i0 r
    exact ⟨m - m', by rw [Int.mul_sub]; omega⟩
  have row : ∀ s, sum (U s) (p^e) = T := fun s => by
    rw [sum_congr (Uv s)]
    refine class_sum n0 vper (cl2 s) fun r hr r' hr' dv => (b.inj odd p1 g e i0 hr' hr ?_).symm
    rw [eN] at dv
    rwa [show (2:Int)^(j+q*s) - 2^(i0+q*r) - (2^(j+q*s) - 2^(i0+q*r')) = 2^(i0+q*r') - 2^(i0+q*r) by omega] at dv
  have column : ∀ r, sum (fun s => U s r) (p^e) = T := fun r => by
    rw [sum_congr (fun s => Uv s r)]
    refine class_sum n0 vper (fun s => cl2 s r) fun s hs s' hs' dv => b.inj odd p1 g e j hs hs' ?_
    rw [eN] at dv
    rwa [show (2:Int)^(j+q*s) - 2^(i0+q*r) - (2^(j+q*s') - 2^(i0+q*r)) = 2^(j+q*s) - 2^(j+q*s') by omega] at dv
  have diag : ∀ l, sum (fun s => U s (s+l)) (p^e) = T := fun l => by
    rw [sum_congr (fun s => Uv s (s+l))]
    refine class_sum n0 vper (fun s => cl2 s (s+l)) fun s hs s' hs' dv => b.inj odd p1 g e 0 hs hs' ?_
    rw [eN] at dv
    -- the common factor `2^j - 2^(i0 + q l)` is plus or minus a power of two
    have nd : ¬ (p:Int) ∣ 2^j - 2^(i0+q*l) := fun c' => by
      have := b.same odd p1 c'
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt jq, Nat.mod_eq_of_lt (by omega)] at this; omega
    have fac : ∀ s, (2:Int)^(j+q*s) - 2^(i0+q*(s+l)) = 2^(0+q*s) * (2^j - 2^(i0+q*l)) := fun s => by
      rw [Int.mul_sub, ← Int.pow_add, ← Int.pow_add, show 0+q*s+j = j+q*s by omega, show 0+q*s+(i0+q*l) = i0+q*(s+l) by rw [Nat.mul_add]; omega]
    rw [fac, fac, ← Int.sub_mul] at dv
    have fin : ∀ m, ((p^(e+1) : Nat):Int) ∣ ((2:Int)^(0+q*s) - 2^(0+q*s')) * 2^m → ((p^(e+1) : Nat):Int) ∣ (2:Int)^(0+q*s) - 2^(0+q*s') := fun m h => by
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
    have f1 := far (p^e)
    have u0 : ∀ r, U (p^e) r = U 0 r := fun r => by
      obtain ⟨w, hw⟩ := round j
      rw [Uv, Uv, hw, Nat.mul_zero, Nat.add_zero, ← vper (2^j - 2^(i0+q*r)) w]; congr 1; omega
    rw [F, sum, row, u0, ← Nat.zero_add (p^e), per] at f1
    have : U 0 0 = 1 := by
      show (if _ then 1 else 0) = 1
      rw [ite_eq_left (by simpa using true_of 0 i0 h0)]
    omega
  have low := triangle on' even per row column diag
  have := sum_odd (f := fun s => sum (U s) (s+1)) (n := p^e) fun s _ => by rw [← F]; exact far s
  omega

/-- in every class of rows some row has a supporting pair at one of the cells `loc a e i` -/
theorem row_near (b : Base p q) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (n : Nat) (d : Word (2^a*p^(n+1)) c a) {e : Int} (h : two c e = true)
    (h' : two c (e+1) = false) {J : Nat} (hJ : a ≤ J) : ∃ k, a ≤ k ∧ k % q = J % q ∧ ∃ i, i < 2*a+1 ∧ two c (loc a e i + 2^k) = true := by
  obtain ⟨k, hk, ck, qu⟩ := quiet b odd p1 g n d (e+1) hJ
  refine ⟨k, hk, ck, ?_⟩
  rcases support d hk h h' with s | ⟨bl, s⟩ | s
  · rw [qu] at s
    obtain ⟨i, l, hi⟩ := S_true s
    exact ⟨i, by omega, by unfold loc; rw [ite_eq_left l, ← hi]; congr 1; omega⟩
  · rw [d.black k _ hk bl, ← d.black a _ (Nat.le_refl a) bl] at s
    obtain ⟨i, l, hi⟩ := S_true s
    exact ⟨a+i, by omega, by unfold loc; rw [ite_eq_right (by omega), ite_eq_left (by omega), ← hi, show a + i - a = i by omega]; congr 1; omega⟩
  · exact ⟨2*a, by omega, by unfold loc; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact s⟩

/-- **Too many rows, all powers.** -/
theorem few_power (b : Base p q) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (n : Nat) (d : Word (2^a*p^(n+1)) c a) {t : Int} (bt : c t = true) : p ≤ 4*a+1 := by
  have on : p^(n+1) % 2 = 1 := by rw [Nat.pow_mod, odd]; simp
  have gN := signed_lift b odd p1 g n
  obtain ⟨e, h, h'⟩ := last_pair d bt
  have pick : ∀ m : Nat, ∃ i, ∃ s : Int, m < (p+1)/2 → i < 2*a+1 ∧ ((p:Int) ∣ s - m ∨ (p:Int) ∣ s + m) ∧ two c (loc a e i + ((2^a : Nat):Int)*s) = true := fun m => by
    by_cases hm : m < (p+1)/2
    · by_cases m0 : m = 0
      · subst m0
        have b1 := two_next h
        have w : c (e+1+1) = false := by unfold two at h'; rw [b1] at h'; exact h'
        have s := d.black a _ (Nat.le_refl _) b1
        rw [w] at s
        obtain ⟨i, l, hi⟩ := S_true s
        exact ⟨i, 0, fun _ => ⟨by omega, Or.inl (by simp), by unfold loc; rw [ite_eq_left l, Int.mul_zero, Int.add_zero]; exact hi⟩⟩
      · obtain ⟨j, hj⟩ := g m (by rw [Nat.mod_eq_of_lt (by omega)]; exact m0)
        obtain ⟨k, hk, ck, i, i1, i2⟩ := row_near b odd p1 g n d h h' (J := a+j) (by omega)
        have pw : (2:Int)^k = ((2^a : Nat):Int)*2^(k-a) := by
          rw [Int.natCast_pow]; show _ = (2:Int)^a * _; rw [← Int.pow_add]; congr 1; omega
        -- `2^(k-a)` and `2^j` are the same modulo `p`
        have dv : (p:Int) ∣ (2:Int)^(k-a) - 2^j := by
          have : (p:Int) ∣ (2:Int)^k - 2^(a+j) := by
            have e1 := Nat.div_add_mod k q; have e2 := Nat.div_add_mod (a+j) q
            have s1 := b.shift (k%q) (k/q); have s2 := b.shift ((a+j)%q) ((a+j)/q)
            rw [Nat.add_comm, e1] at s1; rw [Nat.add_comm, e2, ← ck] at s2
            have := Int.dvd_sub s1 s2
            rwa [show (2:Int)^k - 2^(k%q) - (2^(a+j) - 2^(k%q)) = 2^k - 2^(a+j) by omega] at this
          rw [pw, show (2:Int)^(a+j) = ((2^a : Nat):Int)*2^j by rw [Int.pow_add, Int.natCast_pow]; rfl, ← Int.mul_sub] at this
          exact dvd_row odd this
        refine ⟨i, 2^(k-a), fun _ => ⟨i1, ?_, by rw [← pw]; exact i2⟩⟩
        rcases hj with hj | hj
        · left
          have := congrArg (Nat.cast (R := Int)) hj
          rw [Int.natCast_emod, Int.natCast_emod] at this
          have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 this)
          rw [Int.natCast_pow] at this
          have := Int.dvd_add dv this
          rwa [show (2:Int)^(k-a) - 2^j + (((2:Nat):Int)^j - m) = 2^(k-a) - m by show _ - _ + ((2:Int)^j - _) = _; omega] at this
        · right
          have := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hj)
          rw [Int.natCast_add, Int.natCast_pow] at this
          have := Int.dvd_add dv this
          rwa [show (2:Int)^(k-a) - 2^j + (((2:Nat):Int)^j + m) = 2^(k-a) + m by show _ - _ + ((2:Int)^j + _) = _; omega] at this
    · exact ⟨0, 0, fun c' => (hm c').elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
  have inj : ∀ m, m ∈ List.range ((p+1)/2) → ∀ l, l ∈ List.range ((p+1)/2) → f m = f l → m = l := by
    intro m hm l hl eq
    have hm := List.mem_range.1 hm; have hl := List.mem_range.1 hl
    obtain ⟨s, hs⟩ := hf m; obtain ⟨r, hr⟩ := hf l
    obtain ⟨_, s1, s2⟩ := hs hm; obtain ⟨_, r1, r2⟩ := hr hl
    rw [eq] at s2
    have dv := pair_row gN d s2 r2 (w := s - r) (by rw [Int.mul_sub]; omega)
    have small : ∀ z : Int, (p:Int) ∣ z → z < p → -(p:Int) < z → z = 0 := fun z hz a1 a2 => by
      rcases Int.lt_trichotomy z 0 with y | y | y
      · have := Int.le_of_dvd (by omega) (Int.dvd_neg.2 hz); omega
      · exact y
      · have := Int.le_of_dvd y hz; omega
    rcases s1 with s1 | s1 <;> rcases r1 with r1 | r1
    · have := small _ (Int.dvd_sub (Int.dvd_sub s1 r1) dv) (by omega) (by omega); omega
    · have := small _ (Int.dvd_sub (Int.dvd_sub s1 r1) dv) (by omega) (by omega); omega
    · have := small _ (Int.dvd_sub (Int.dvd_sub s1 r1) dv) (by omega) (by omega); omega
    · have := small _ (Int.dvd_sub (Int.dvd_sub s1 r1) dv) (by omega) (by omega); omega
  have nd := nodup_map_of_inj f List.nodup_range inj
  have := nd.length_le_of_subset (l₂ := List.range (2*a+1)) fun y hy => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
    obtain ⟨s, hs⟩ := hf m
    exact List.mem_range.2 (hs (List.mem_range.1 hm)).1
  simp only [List.length_map, List.length_range] at this
  omega
end

/-- **No period `2^a p^e`, second kind.** Let every nonzero residue modulo the odd number `p` be a power of two or minus a power of two, let `2^(p-1)` be `1`
modulo `p` but not modulo `p^2`, and let `p > 4a + 1`. Then for every `e ≥ 1` the center has no period `2^a p^e` from some step on, unless it is white at every step. -/
theorem no_signed_power {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {p a : Nat} (odd : p % 2 = 1) (g : Signed p)
    (f : 2^(p-1) % p = 1) (w : 2^(p-1) % p^2 ≠ 1) (many : 4*a+1 < p) (e : Nat) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*p^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  white_of_words m white (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))) (fun c k d s => by
    cases bs : c s with
    | false => rfl
    | true =>
      obtain ⟨q, b⟩ := base odd (by omega) f w
      have := few_power b odd (by omega) g e (early (by rw [Nat.pow_mod, odd]; simp) d) bs
      omega) hc

example {x : Nat → Int → Bool} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {a : Nat} (ha : a ≤ 11) (e : Nat)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*47^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_signed_power m white (by decide) signed47 (by decide +kernel) (by decide +kernel) (by omega) e hc
#print axioms no_signed_power
end Ruliology.CellularAutomata.Rule30PairEcho
