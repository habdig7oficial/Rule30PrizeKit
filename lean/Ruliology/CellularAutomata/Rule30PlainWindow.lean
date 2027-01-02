module

public import Ruliology.CellularAutomata.Rule30AnyWindow
public import Ruliology.CellularAutomata.Rule30PairEcho

/-!
# Rule 30 in a small window, Rule 90 at every other cell: a center that repeats

A plain world has Rule 30 at the cells `-m, …, K` and Rule 90 at every other cell, with no other rule anywhere. It is not Rule 30, and nothing here decides Problem 1.

* `plain_window`: Rule 30 at the eleven cells `-8, …, 2`, Rule 90 at every other cell, and the six black cells -10, -9, -6, -4, 3 and 4 at the start. The center is
  `00010011` again and again, from tick 0 on.
* `only_center`: no other column of this world is eventually periodic.
* `six_cells`, `three_cells`: two smaller worlds, with Rule 30 at `-5, …, 0` and at `-2, …, 0`. Their centers are `0010` and `01` again and again.
* `follows`: the general tool. If a finite table passes finite checks (`Table.Good`), the world follows the table at every tick.

**Method.** Let `h` be black at the ticks `0, 2^n, 2 * 2^n, …` and let `E` be the sum of `h` at the delays `1, 2, 4, 8, …`. In such a world every column near the center is a sum
of finitely many delayed copies of `h` and `E` (`form`). A Rule 90 half answers a column with its sum over the delays `1, 3, 7, …`, and by `Rule30PairEcho.S_S` this takes forms to
forms (`S_form`). In the window the color of `E` is known from the phase alone, except at the multiples of `2^n` (`E_phase`), where the check goes through all possible colors.

**Limits.** These are single examples. `Rule30AnyWindow` has a repeating center for a window of every size, but its worlds need a few cells with other rules. Whether plain worlds
with a repeating center exist for every size is open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PlainWindow

open Rule30Jen (rule EventuallyPeriodic allLists mem_allLists)
open Rule30PairEcho (S S_S S_xor S_shift S_congr S_ext S_false)
open Rule30JenFixedRules (jen)
open Rule30AnyWindow (single single_before single_end run)

/-! ## Two sequences -/

/-- black at the multiples of `2^n`, from tick `0` on -/
def h (n : Nat) (t : Int) : Bool := decide (0 ≤ t) && decide (t % (2^n : Nat) = 0)

/-- the sum of `h` at the delays `1, 2, 4, 8, …` -/
def E (n : Nat) (t : Int) : Bool := S (h n) (t.toNat+1) t

theorem h_neg {n : Nat} {t : Int} (ht : t < 0) : h n t = false := by unfold h; rw [decide_eq_false (by omega)]; rfl

theorem lt_pow (t : Int) {k : Nat} (hk : t.toNat ≤ k) : t < 2^k := by
  have a : t.toNat < 2^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hk)
  have b : ((t.toNat : Nat) : Int) < ((2^k : Nat) : Int) := by exact_mod_cast a
  rw [Int.natCast_pow] at b
  have : t ≤ t.toNat := by omega
  exact Int.lt_of_le_of_lt this b

theorem E_eq {n k : Nat} {t : Int} (ht : t < 2^k) : E n t = S (h n) k t := by
  unfold E
  rcases Nat.le_total (t.toNat+1) k with g | g
  · exact (S_ext (fun _ => h_neg) g (lt_pow t (by omega))).symm
  · exact S_ext (fun _ => h_neg) g ht

theorem E_neg {n : Nat} {t : Int} (ht : t ≤ 0) : E n t = false := by
  rw [E_eq (k := 0) (by simpa using (by omega : t < 1))]; rfl

theorem pow_pos (i : Nat) : (0:Int) < 2^i := Int.pow_pos (by decide)

/-- away from the multiples of `2^n` the color of `E` depends on the phase alone -/
theorem E_phase {n : Nat} {q r : Int} (hq : 0 ≤ q) (h0 : 0 < r) (h1 : r < (2^n : Nat)) : E n (2^n * q + r) = E n r := by
  have pn := pow_pos n
  rw [Int.natCast_pow] at h1
  have big : 0 ≤ (2:Int)^n * q := Int.mul_nonneg (by omega) hq
  have a := lt_pow (2^n*q+r) (k := (2^n*q+r).toNat) (Nat.le_refl _)
  rw [E_eq a, E_eq (k := (2^n*q+r).toNat) (by omega)]
  have s := S_shift (h n) (-(2^n*q)) (2^n*q+r).toNat r
  rw [show r - -((2:Int)^n*q) = 2^n*q + r by omega] at s
  rw [← s]
  refine S_congr fun i _ => ?_
  have pi := pow_pos i
  show h n (r - 2^i - -(2^n*q)) = h n (r - 2^i)
  rw [show r - 2^i - -((2:Int)^n*q) = (r - 2^i) + 2^n*q by omega]
  unfold h
  rw [show ((2^n : Nat):Int) = 2^n from Int.natCast_pow _ _, Int.add_mul_emod_self_left]
  by_cases c : (2:Int)^i ≤ r
  · rw [decide_eq_true (show 0 ≤ r - 2^i + 2^n*q by omega), decide_eq_true (show 0 ≤ r - (2:Int)^i by omega)]
  · rw [decide_eq_false (show ¬ 0 ≤ r - (2:Int)^i by omega), Bool.false_and]
    have : ¬ (r - 2^i) % (2:Int)^n = 0 := by
      rcases Nat.lt_or_ge i n with l | l
      · have : (2:Int)^i < 2^n := by exact_mod_cast Nat.pow_lt_pow_right (by decide) l
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · rw [show (2:Int)^i = 2^n * 2^(i-n) by rw [← Int.pow_add]; congr 1; omega, Int.sub_eq_add_neg, ← Int.mul_neg, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [decide_eq_false this, Bool.and_false]

/-! ## Sums of delayed copies -/

/-- the sum of the copies of `f` with the delays in the list -/
def sum (f : Int → Bool) : List Int → Int → Bool
  | [], _ => false
  | d :: l, t => xor (f (t-d)) (sum f l t)

/-- copies of `h` with the delays `a` and copies of `E` with the delays `b` -/
def form (n : Nat) (a b : List Int) (t : Int) : Bool := xor (sum (h n) a t) (sum (E n) b t)

theorem sum_append (f : Int → Bool) (a b : List Int) (t : Int) : sum f (a ++ b) t = xor (sum f a t) (sum f b t) := by
  induction a with
  | nil => simp [sum]
  | cons d a ih => rw [List.cons_append, sum, sum, ih, Bool.xor_assoc]

theorem sum_map (f : Int → Bool) (c : Int) (a : List Int) (t : Int) : sum f (a.map (· - c)) t = sum f a (t+c) := by
  induction a with
  | nil => rfl
  | cons d a ih => rw [List.map_cons, sum, sum, ih]; congr 2; omega

theorem sum_congr {f g : Int → Bool} {a : List Int} {t : Int} (e : ∀ d, d ∈ a → f (t-d) = g (t-d)) : sum f a t = sum g a t := by
  induction a with
  | nil => rfl
  | cons d a ih => rw [sum, sum, e d (by simp), ih fun c hc => e c (by simp [hc])]

theorem sum_two {f : Int → Bool} {a : List Int} {t s : Int} (e : ∀ d, d ∈ a → f (t-d) = f (s-d)) : sum f a t = sum f a s := by
  induction a with
  | nil => rfl
  | cons d a ih => rw [sum, sum, e d (by simp), ih fun c hc => e c (by simp [hc])]

theorem sum_false {f : Int → Bool} {a : List Int} {t : Int} (e : ∀ d, d ∈ a → f (t-d) = false) : sum f a t = false := by
  induction a with
  | nil => rfl
  | cons d a ih => rw [sum, e d (by simp), ih fun c hc => e c (by simp [hc])]; rfl

theorem sum_erase (f : Int → Bool) {d : Int} {a : List Int} (hd : d ∈ a) (t : Int) : sum f a t = xor (f (t-d)) (sum f (a.erase d) t) := by
  induction a with
  | nil => simp at hd
  | cons c a ih =>
    by_cases e : c = d
    · rw [e, List.erase_cons_head, sum]
    · rw [List.erase_cons_tail (by simpa using e), sum, sum, ih (by simpa [Ne.symm e] using hd)]
      cases f (t-c) <;> cases f (t-d) <;> simp

/-- every delay in the list comes an even number of times -/
def pairs : Nat → List Int → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k+1, d :: l => l.contains d && pairs k (l.erase d)

theorem sum_pairs (f : Int → Bool) (t : Int) : ∀ (k : Nat) (l : List Int), pairs k l = true → sum f l t = false
  | 0, [], _ => rfl
  | _+1, [], _ => rfl
  | 0, _ :: _, e => by cases e
  | k+1, d :: l, e => by
    rw [pairs, Bool.and_eq_true] at e
    rw [sum, sum_erase f (d := d) (by simpa using e.1), sum_pairs f t k _ e.2]; simp

theorem S_sum (f : Int → Bool) (k : Nat) (a : List Int) (t : Int) : S (sum f a) k t = sum (S f k) a t := by
  induction a with
  | nil => exact S_false fun _ _ => rfl
  | cons d a ih =>
    rw [show sum f (d :: a) = fun s => xor ((fun s => f (s-d)) s) (sum f a s) from rfl, S_xor, S_shift, ih, sum]

/-- the echo of the echo -/
theorem S_E {n k : Nat} {t : Int} (ht : t < 2^k) : S (E n) k t = xor (E n t) (h n (t-1)) := by
  rw [S_congr (g := S (h n) k) fun i _ => E_eq (by have := pow_pos i; omega), S_S, h_neg (t := t - 2^k) (by omega), Bool.xor_false, E_eq ht]

/-- **The sum of a form over the delays `1, 2, 4, …` is a form.** -/
theorem S_form {n k : Nat} {a b : List Int} {t : Int} (ha : ∀ d, d ∈ a → t - d < 2^k) (hb : ∀ d, d ∈ b → t - d < 2^k) :
    S (form n a b) k t = xor (sum (E n) a t) (xor (sum (E n) b t) (sum (h n) b (t-1))) := by
  rw [show form n a b = fun s => xor (sum (h n) a s) (sum (E n) b s) from rfl, S_xor, S_sum, S_sum, sum_congr fun d hd => (E_eq (ha d hd)).symm]
  congr 1
  rw [sum_congr (f := S (E n) k) (g := fun s => xor (E n s) (h n (s-1))) fun d hd => S_E (hb d hd)]
  clear ha hb
  induction b with
  | nil => rfl
  | cons d b ih =>
    rw [sum, sum, sum, ih, show t - d - 1 = t - 1 - d by omega]
    cases E n (t-d) <;> cases h n (t-1-d) <;> simp

/-! ## A Rule 90 half with a finite start -/

/-- what comes back to the end of a half-line if its first row is the sum of the states `single j` for `j` in the list -/
def back : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | j :: l, t, i => xor (single (t+j) i) (back l t i)

theorem back_zero (l : List Nat) (t : Nat) : back l (t+1) 0 = back l t 1 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [back, back, ih, show t+1+j = t+j+1 by omega, single]

theorem back_succ (l : List Nat) (t i : Nat) : back l (t+1) (i+1) = xor (back l t i) (back l t (i+2)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [back, back, back, ih, show t+1+j = t+j+1 by omega, single]
    cases single (t+j) i <;> cases single (t+j) (i+2) <;> cases back l t i <;> cases back l t (i+2) <;> rfl

theorem back_far {l : List Nat} {i : Nat} (e : ∀ j, j ∈ l → j < i) : back l 0 i = false := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [back, single_before _ _ (by have := e j (by simp); omega), ih fun c hc => e c (by simp [hc])]; rfl

/-- the end of the half-line, `t ≥ 0`: the returns are the powers of two, and `E (s) xor E (s - 2^n)` is black exactly at these -/
theorem single_form (n t : Nat) : single t 0 = xor (E n ((t:Int)+2)) (E n ((t:Int)+2-(2^n : Nat))) := by
  have lo := Nat.log2_self_le (n := t+1) (by omega)
  have hi := Nat.lt_log2_self (n := t+1)
  generalize (t+1).log2 = k at lo hi
  have pn := pow_pos n
  have p : (2:Int)^(k+1) = 2*2^k := by rw [Int.pow_succ]; omega
  have lo' : (2:Int)^k ≤ t+1 := by exact_mod_cast lo
  have hi' : (t:Int)+1 < 2^(k+1) := by exact_mod_cast hi
  have q : (2:Int)^(k+2) = 2*2^(k+1) := by rw [Int.pow_succ]; omega
  have pk := pow_pos k
  have one : ∀ s : Int, xor (h n s) (h n (s - (2^n : Nat))) = decide (s = 0) := fun s => by
    unfold h
    rw [show ((2^n : Nat):Int) = 2^n from Int.natCast_pow _ _, Int.sub_emod_right]
    by_cases c : s = 0
    · rw [c, decide_eq_false (show ¬ (0:Int) ≤ 0 - 2^n by omega)]; simp
    · rw [decide_eq_false c]
      by_cases g : 2^n ≤ s
      · rw [decide_eq_true (show 0 ≤ s - (2:Int)^n by omega), decide_eq_true (show 0 ≤ s by omega)]; simp
      · rw [decide_eq_false (show ¬ 0 ≤ s - (2:Int)^n by omega)]
        by_cases z : 0 ≤ s
        · rw [Int.emod_eq_of_lt z (by omega), decide_eq_false c]; simp
        · rw [decide_eq_false z]; simp
  rw [single_end lo hi, E_eq (k := k+2) (by omega), E_eq (t := (t:Int)+2-(2^n : Nat)) (k := k+2) (by rw [Int.natCast_pow]; show _ - (2:Int)^n < _; omega),
    ← S_shift, ← S_xor, S_congr (g := fun s => decide (s = 0)) fun i _ => one _, S,
    S_false fun i hi => decide_eq_false (by have : (2:Int)^i ≤ 2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : i ≤ k)
                                            omega), Bool.false_xor]
  have e : ((2^(k+1) : Nat):Int) = 2^(k+1) := Int.natCast_pow _ _
  by_cases c : t + 2 = 2^(k+1)
  · rw [decide_eq_true c, decide_eq_true (by omega)]
  · rw [decide_eq_false c, decide_eq_false (by omega)]

theorem echo_S {f : Nat → Bool} {g : Int → Bool} {t : Nat} (e : ∀ s, s < t → f s = g s) : ∀ k, 2^k ≤ t+1 →
    Rule30NinetyWest.echo f k t = xor (S g (k+1) ((t:Int)+1)) (g t)
  | 0, _ => by show false = xor (xor false (g ((t:Int)+1-1))) _; rw [show (t:Int)+1-1 = t by omega]; simp
  | k+1, hk => by
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have pk := Nat.two_pow_pos k
    rw [Rule30NinetyWest.echo, echo_S e k (by omega), e _ (by omega), Int.ofNat_sub hk, Int.natCast_pow]
    show xor _ (g ((t:Int)+1-2^(k+1))) = xor (xor (S g (k+1) ((t:Int)+1)) (g ((t:Int)+1-2^(k+1)))) (g t)
    cases S g (k+1) ((t:Int)+1) <;> cases g t <;> cases g ((t:Int)+1-2^(k+1)) <;> rfl

/-- **The end of a Rule 90 half** is the echo of its border, plus the returns of its first row. -/
theorem half {x : Nat → Int → Bool} {g : Int → Bool} {J : List Nat} (west : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1)))
    (first : ∀ i : Nat, x 0 (-((i+1 : Nat):Int)) = back J 0 i) (white : ∀ t, t < 0 → g t = false) {t : Nat} (e : ∀ s, s < t → x s 0 = g s) {l : Nat} (hl : (t:Int)+1 < 2^l) :
    x t (-1) = xor (xor (S g l ((t:Int)+1)) (g t)) (back J t 0) := by
  let y : Nat → Int → Bool := fun t p => if p < 0 then xor (x t p) (back J t (-p-1).toNat) else x t p
  have at_ : ∀ t (i : Nat), y t (-((i+1 : Nat):Int)) = xor (x t (-((i+1 : Nat):Int))) (back J t i) := fun t i => by
    simp only [y]; rw [ite_eq_left (by omega)]; congr 2; omega
  have wy : ∀ t p, p < 0 → y (t+1) p = xor (y t (p-1)) (y t (p+1)) := fun t p hp => by
    obtain ⟨i, rfl⟩ : ∃ i : Nat, p = -((i+1 : Nat):Int) := ⟨(-p-1).toNat, by omega⟩
    rw [at_, west t _ hp, show -((i+1 : Nat):Int) - 1 = -((i+1+1 : Nat):Int) by omega, at_]
    cases i with
    | zero =>
      have : y t (-((0+1 : Nat):Int)+1) = x t (-((0+1 : Nat):Int)+1) := by simp [y]
      rw [this, back_zero]
      cases x t (-((0+1+1 : Nat):Int)) <;> cases x t (-((0+1 : Nat):Int)+1) <;> cases back J t (0+1) <;> rfl
    | succ i =>
      rw [show -((i+1+1 : Nat):Int)+1 = -((i+1 : Nat):Int) by omega, at_, back_succ]
      cases x t (-((i+1+1+1 : Nat):Int)) <;> cases x t (-((i+1 : Nat):Int)) <;> cases back J t i <;> cases back J t (i+2) <;> rfl
  have zero : ∀ p : Int, p < -((0:Nat):Int) → y 0 p = false := fun p hp => by
    obtain ⟨i, rfl⟩ : ∃ i : Nat, p = -((i+1 : Nat):Int) := ⟨(-p-1).toNat, by omega⟩
    rw [at_, first]; simp
  have lo := Nat.log2_self_le (n := t+1) (by omega)
  have hi := Nat.lt_log2_self (n := t+1)
  generalize (t+1).log2 = k at lo hi
  have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
  have hi' : (t:Int)+1 < 2^(k+1) := by exact_mod_cast hi
  have r := Rule30NinetyWest.rest wy k t lo
  rw [Rule30NinetyWest.outside wy zero _ _ (by omega), Bool.xor_false, echo_S (g := g) (fun s hs => by show y s 0 = _; rw [← e s hs]; simp [y]) k lo,
    show (-1:Int) = -((0+1 : Nat):Int) from rfl, at_] at r
  have same : S g (k+1) ((t:Int)+1) = S g l ((t:Int)+1) := by
    rcases Nat.le_total (k+1) l with c | c
    · exact (S_ext white c hi').symm
    · exact S_ext white c hl
  rw [same] at r
  rw [← r]; show _ = xor (xor (x t (-1)) _) _; cases x t (-1) <;> cases back J t 0 <;> rfl

/-! ## The check in the window -/

/-- the color of a form at tick `2^n * q + r`, if `o j` is the color of `E` at tick `2^n * (q+j)` -/
def val (n : Nat) (a b : List Int) (r : Int) (o : Int → Bool) : Bool :=
  xor (a.foldr (fun d s => xor (decide ((r-d) % (2^n : Nat) = 0)) s) false)
    (b.foldr (fun d s => xor (if (r-d) % (2^n : Nat) = 0 then o ((r-d) / (2^n : Nat)) else E n ((r-d) % (2^n : Nat))) s) false)

theorem form_val {n : Nat} {a b : List Int} {q r : Int} (ha : ∀ d, d ∈ a → d ≤ 2^n*q+r) (hb : ∀ d, d ∈ b → d ≤ 2^n*q+r) :
    form n a b (2^n*q+r) = val n a b r fun j => E n (2^n*(q+j)) := by
  have pn := pow_pos n
  have c : ((2^n : Nat):Int) = 2^n := Int.natCast_pow _ _
  unfold form val
  congr 1
  · induction a with
    | nil => rfl
    | cons d a ih =>
      rw [sum, List.foldr_cons, ih fun e he => ha e (by simp [he])]; congr 1
      have := ha d (by simp)
      unfold h; rw [decide_eq_true (by omega), Bool.true_and, c, show 2^n*q+r-d = (r-d) + 2^n*q by omega, Int.add_mul_emod_self_left]
  · induction b with
    | nil => rfl
    | cons d b ih =>
      rw [sum, List.foldr_cons, ih fun e he => hb e (by simp [he])]; congr 1
      have hd := hb d (by simp)
      have dm := Int.mul_ediv_add_emod (r-d) (2^n)
      have m0 := Int.emod_nonneg (r-d) (show (2:Int)^n ≠ 0 by omega)
      have m1 := Int.emod_lt_of_pos (r-d) pn
      have split : 2^n*q+r-d = 2^n*(q+(r-d)/2^n) + (r-d)%2^n := by rw [Int.mul_add]; omega
      rw [c, split]
      by_cases z : (r-d)%2^n = 0
      · rw [ite_eq_left z, z, Int.add_zero]
      · rw [ite_eq_right z]
        refine E_phase ?_ (by omega) (by rw [c]; exact m1)
        refine Classical.byContradiction fun neg => ?_
        have := Int.mul_le_mul_of_nonneg_left (show q+(r-d)/2^n ≤ -1 by omega) (Int.le_of_lt pn)
        omega

theorem val_congr {n : Nat} {a b : List Int} {r : Int} {o o' : Int → Bool} (e : ∀ d, d ∈ b → o ((r-d) / (2^n : Nat)) = o' ((r-d) / (2^n : Nat))) :
    val n a b r o = val n a b r o' := by
  unfold val; congr 1
  induction b with
  | nil => rfl
  | cons d b ih => rw [List.foldr_cons, List.foldr_cons, ih fun c hc => e c (by simp [hc]), e d (by simp)]

/-! ## The tables -/

/-- A plain world with its table. Rule 30 at the cells `-m, …, K`, period `2^n`. Entry `i` of `a` and `b` is the form of column `-m-1+i`. -/
structure Table where
  n : Nat
  m : Nat
  K : Nat
  /-- the black cells of the first row -/
  cells : List Int
  a : List (List Int)
  b : List (List Int)
  /-- the first rows of the two halves as sums of states `single j` -/
  right : List Nat
  left : List Nat
  /-- ticks before tick `0` at which the formula of the returns has to be corrected -/
  fixRight : List Int
  fixLeft : List Int

namespace Table

variable (T : Table)

def A (i : Nat) : List Int := T.a.getD i []
def B (i : Nat) : List Int := T.b.getD i []

/-- the color of column `-m-1+i` at tick `t` -/
def col (i : Nat) (t : Int) : Bool := form T.n (T.A i) (T.B i) t

/-- The rules: Rule 30 in the window, Rule 90 at every other cell. -/
def rules (p : Int) (l c r : Bool) : Bool := if -(T.m:Int) ≤ p ∧ p ≤ T.K then rule l c r else xor l r

def start (p : Int) : Bool := decide (p ∈ T.cells)

/-- the world -/
def world : Nat → Int → Bool := run T.rules T.start

/-- the identity at one end of the window: column `u` is the answer of the half to column `v` -/
def Answer (v u : Nat) (J : List Nat) (N : List Int) : Prop :=
  (∀ d, d ∈ N → d < 0) ∧
  pairs 200 (T.A u ++ (T.A v ++ (T.B v ++ (N ++ N.map (· - (-(2^T.n : Nat) : Int)))))) = true ∧
  pairs 200 (T.B u ++ (T.B v ++ ((T.A v).map (· - 1) ++ ((T.B v).map (· - 1) ++
    (J.map (fun j : Nat => -((j:Int)+2)) ++ J.map fun j : Nat => -((j:Int)+2-(2^T.n : Nat))))))) = true

instance (v u : Nat) (J : List Nat) (N : List Int) : Decidable (T.Answer v u J N) := by unfold Answer; infer_instance

/-- number of columns in the table, and the widths used by the checks -/
def width : Nat := T.m + T.K + 3

/-- The finite checks. All delays lie between `-c` and `c`, and `2 * w + 1` colors of `E` are free. -/
structure Good (c w : Nat) : Prop where
  small : ∀ i, i < T.width → ∀ d, d ∈ T.A i ++ T.B i → -(c:Int) ≤ d ∧ d ≤ c
  white : ∀ i, i < T.width → ∀ s, s < c → T.col i (-((s+1 : Nat):Int)) = false
  early : ∀ t, t < c → ∀ i, i < T.m+T.K+1 → T.col (i+1) ((t+1 : Nat):Int) = rule (T.col i t) (T.col (i+1) t) (T.col (i+2) t)
  near : ∀ i, i < T.width → ∀ d, d ∈ T.B i → ∀ r, r < 2^T.n+1 → -(w:Int) ≤ ((r:Nat)-d) / (2^T.n : Nat) ∧ ((r:Nat)-d) / (2^T.n : Nat) ≤ w
  late : ∀ o, o ∈ allLists (2*w+1) → ∀ r, r < 2^T.n → ∀ i, i < T.m+T.K+1 →
    val T.n (T.A (i+1)) (T.B (i+1)) ((r+1 : Nat):Int) (fun j => o.getD (j+w).toNat false) =
      rule (val T.n (T.A i) (T.B i) (r:Nat) fun j => o.getD (j+w).toNat false) (val T.n (T.A (i+1)) (T.B (i+1)) (r:Nat) fun j => o.getD (j+w).toNat false)
        (val T.n (T.A (i+2)) (T.B (i+2)) (r:Nat) fun j => o.getD (j+w).toNat false)
  first : ∀ i, i < T.width → T.start (-(T.m:Int)-1+i) = T.col i 0
  row : ∀ d, d ∈ T.cells → -(T.m:Int)-1-c < d ∧ d < T.K+1+c
  halves : (∀ j, j ∈ T.right ++ T.left → j < c) ∧ ∀ i, i < c → T.start (T.K+1+i) = back T.right 0 i ∧ T.start (-(T.m:Int)-1-i) = back T.left 0 i
  east : T.Answer (T.m+T.K+1) (T.m+T.K+2) T.right T.fixRight
  west : T.Answer 1 0 T.left T.fixLeft

variable {T} {c w : Nat}

theorem col_white (g : T.Good c w) {i : Nat} (hi : i < T.width) (t : Int) (ht : t < 0) : T.col i t = false := by
  by_cases f : -(c:Int) ≤ t
  · have := g.white i hi (-t-1).toNat (by omega)
    rwa [show -(((-t-1).toNat+1 : Nat):Int) = t by omega] at this
  · unfold col form
    rw [sum_false fun d hd => h_neg (by have := (g.small i hi d (by simp [hd])).1; omega), sum_false fun d hd => E_neg (by have := (g.small i hi d (by simp [hd])).1; omega)]; rfl

/-- the window follows Rule 30 at every tick -/
theorem col_step (g : T.Good c w) (t : Nat) {i : Nat} (hi : i < T.m+T.K+1) :
    T.col (i+1) ((t+1 : Nat):Int) = rule (T.col i t) (T.col (i+1) t) (T.col (i+2) t) := by
  by_cases f : t < c
  · exact g.early t f i hi
  have pn := Nat.two_pow_pos T.n
  have dm := Nat.div_add_mod t (2^T.n)
  have ml := Nat.mod_lt t pn
  have dm' : (2:Int)^T.n * ((t / 2^T.n : Nat):Int) + ((t % 2^T.n : Nat):Int) = t := by
    rw [show (2:Int)^T.n = ((2^T.n : Nat):Int) from (Int.natCast_pow _ _).symm]; exact_mod_cast dm
  let o : Int → Bool := fun j => E T.n (2^T.n*(((t / 2^T.n : Nat):Int)+j))
  let l : List Bool := (List.range (2*w+1)).map fun e : Nat => o ((e:Int)-w)
  have get : ∀ j : Int, -(w:Int) ≤ j → j ≤ w → o j = l.getD (j+w).toNat false := fun j h0 h1 => by
    simp only [l]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    show o j = o _; congr 1; omega
  have here : ∀ i, i < T.width → ∀ r : Nat, r < 2^T.n+1 → c ≤ 2^T.n*(t / 2^T.n)+r →
      T.col i (2^T.n*((t / 2^T.n : Nat):Int)+(r:Nat)) = val T.n (T.A i) (T.B i) (r:Nat) fun j => l.getD (j+w).toNat false := fun i hi r hr hc => by
    have hc' : (c:Int) ≤ 2^T.n*((t / 2^T.n : Nat):Int)+(r:Nat) := by
      rw [show (2:Int)^T.n = ((2^T.n : Nat):Int) from (Int.natCast_pow _ _).symm]; exact_mod_cast hc
    unfold col
    rw [form_val (fun d hd => by have := (g.small i hi d (by simp [hd])).2; omega) (fun d hd => by have := (g.small i hi d (by simp [hd])).2; omega)]
    exact val_congr fun d hd => by have := g.near i hi d hd r hr; exact get _ this.1 this.2
  have W : T.width = T.m+T.K+3 := rfl
  have a := here (i+1) (by omega) (t % 2^T.n + 1) (by omega) (by omega)
  have b0 := here i (by omega) (t % 2^T.n) (by omega) (by omega)
  have b1 := here (i+1) (by omega) (t % 2^T.n) (by omega) (by omega)
  have b2 := here (i+2) (by omega) (t % 2^T.n) (by omega) (by omega)
  rw [dm'] at b0 b1 b2
  rw [show (2:Int)^T.n*((t / 2^T.n : Nat):Int)+((t % 2^T.n + 1 : Nat):Int) = ((t+1 : Nat):Int) by omega] at a
  rw [a, b0, b1, b2]
  have len : l.length = 2*w+1 := by simp [l]
  exact g.late l (by have := mem_allLists l; rwa [len] at this) _ ml i hi

theorem sum_fix {n : Nat} {N : List Int} (neg : ∀ d, d ∈ N → d < 0) (t : Nat) : sum (h n) (N ++ N.map (· - (-(2^n : Nat) : Int))) t = false := by
  rw [sum_append, sum_map]
  induction N with
  | nil => rfl
  | cons d N ih =>
    have e : h n ((t:Int)-d) = h n ((t:Int)+(-(2^n : Nat):Int)-d) := by
      have hd := neg d (by simp)
      have pn := pow_pos n
      unfold h; rw [show ((2^n : Nat):Int) = 2^n from Int.natCast_pow _ _, show (t:Int)+-2^n-d = t-d-2^n by omega, Int.sub_emod_right]
      by_cases f : 2^n ≤ (t:Int)-d
      · rw [decide_eq_true (show 0 ≤ (t:Int)-d by omega), decide_eq_true (show 0 ≤ (t:Int)-d-2^n by omega)]
      · rw [decide_eq_false (show ¬ 0 ≤ (t:Int)-d-2^n by omega), Int.emod_eq_of_lt (by omega) (by omega), decide_eq_false (show ¬ (t:Int)-d = 0 by omega)]; simp
    have i := ih fun c hc => neg c (by simp [hc])
    rw [sum, sum, ← e]; revert i
    cases h n ((t:Int)-d) <;> cases sum (h n) N t <;> cases sum (h n) N ((t:Int)+(-(2^n : Nat):Int)) <;> simp

theorem back_form (n : Nat) (J : List Nat) (t : Nat) :
    back J t 0 = sum (E n) (J.map (fun j : Nat => -((j:Int)+2)) ++ J.map fun j : Nat => -((j:Int)+2-(2^n : Nat))) t := by
  rw [sum_append]
  induction J with
  | nil => rfl
  | cons j J ih =>
    rw [back, ih, single_form n, List.map_cons, List.map_cons, sum, sum, show (t:Int) - -((j:Int)+2) = ((t+j : Nat):Int)+2 by omega,
      show (t:Int) - -((j:Int)+2-(2^n : Nat)) = ((t+j : Nat):Int)+2-(2^n : Nat) by omega]
    generalize sum (E n) _ _ = a; generalize sum (E n) _ _ = b; generalize E n _ = c; generalize E n _ = d
    revert a b c d; decide

/-- the answer of a half to column `v` is column `u` -/
theorem answer (g : T.Good c w) {v u : Nat} {J : List Nat} {N : List Int} (hv : v < T.width) (e : T.Answer v u J N) (t : Nat) {l : Nat} (hl : (t:Int)+1+c < 2^l) :
    T.col u t = xor (xor (S (T.col v) l ((t:Int)+1)) (T.col v t)) (back J t 0) := by
  have p := sum_pairs (h T.n) t _ _ e.2.1
  have q := sum_pairs (E T.n) t _ _ e.2.2
  rw [sum_append, sum_append, sum_append, sum_fix e.1] at p
  rw [sum_append, sum_append, sum_append, sum_append, sum_map, sum_map, ← back_form] at q
  have s : S (T.col v) l ((t:Int)+1) = _ := S_form (fun d hd => by have := (g.small v hv d (by simp [hd])).1; omega) (fun d hd => by have := (g.small v hv d (by simp [hd])).1; omega)
  rw [s, show (t:Int)+1-1 = t by omega]
  unfold col form
  revert p q
  generalize sum (h T.n) (T.A u) t = a1; generalize sum (h T.n) (T.A v) t = a2; generalize sum (h T.n) (T.B v) t = a3
  generalize sum (E T.n) (T.B u) t = b1; generalize sum (E T.n) (T.B v) t = b2; generalize sum (E T.n) (T.A v) ((t:Int)+1) = b3
  generalize sum (E T.n) (T.B v) ((t:Int)+1) = b4; generalize back J t 0 = b5
  revert a1 a2 a3 b1 b2 b3 b4 b5; decide

theorem start_right (g : T.Good c w) (i : Nat) : T.start (T.K+1+i) = back T.right 0 i := by
  by_cases f : i < c
  · exact (g.halves.2 i f).1
  · rw [back_far fun j hj => by have := g.halves.1 j (by simp [hj]); omega]
    exact decide_eq_false fun m => by have := (g.row _ m).2; omega

theorem start_left (g : T.Good c w) (i : Nat) : T.start (-(T.m:Int)-1-i) = back T.left 0 i := by
  by_cases f : i < c
  · exact (g.halves.2 i f).2
  · rw [back_far fun j hj => by have := g.halves.1 j (by simp [hj]); omega]
    exact decide_eq_false fun m => by have := (g.row _ m).1; omega

theorem outer {t : Nat} {p : Int} (hp : p < -(T.m:Int) ∨ (T.K:Int) < p) : T.world (t+1) p = xor (T.world t (p-1)) (T.world t (p+1)) := by
  show T.rules p _ _ _ = _; unfold rules; rw [ite_eq_right (by omega)]; rfl

theorem inner {t : Nat} {p : Int} (h0 : -(T.m:Int) ≤ p) (h1 : p ≤ T.K) : T.world (t+1) p = rule (T.world t (p-1)) (T.world t p) (T.world t (p+1)) := by
  show T.rules p _ _ _ = _; unfold rules; rw [ite_eq_left ⟨h0, h1⟩]; rfl

/-- **A table that passes the finite checks describes its world at every tick.** -/
theorem follows (g : T.Good c w) (t : Nat) : ∀ i : Nat, i < T.width → T.world t (-(T.m:Int)-1+i) = T.col i t := by
  have W : T.width = T.m+T.K+3 := rfl
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro i hi
    have big := lt_pow ((t:Int)+1+c) (k := ((t:Int)+1+c).toNat) (Nat.le_refl _)
    by_cases west : i = 0
    · have a := half (x := fun t p => T.world t (-(T.m:Int)+p)) (g := T.col 1) (J := T.left) (t := t) (l := ((t:Int)+1+c).toNat)
        (fun t p hp => by show T.world _ _ = _; rw [outer (Or.inl (by omega)), show -(T.m:Int)+p-1 = -(T.m:Int)+(p-1) by omega, show -(T.m:Int)+p+1 = -(T.m:Int)+(p+1) by omega])
        (fun i => by show T.start _ = _; rw [← start_left g]; congr 1; omega) (col_white g (by omega))
        (fun s hs => by show T.world s _ = _; rw [← ih s hs 1 (by omega)]; congr 1; omega) (by omega)
      rw [west, answer g (by omega) g.west t big, ← a]; show T.world _ _ = T.world _ _; congr 1; omega
    by_cases east : i = T.m+T.K+2
    · have a := half (x := fun t p => T.world t ((T.K:Int)-p)) (g := T.col (T.m+T.K+1)) (J := T.right) (t := t) (l := ((t:Int)+1+c).toNat)
        (fun t p hp => by show T.world _ _ = _; rw [outer (Or.inr (by omega)), Bool.xor_comm, show (T.K:Int)-p+1 = (T.K:Int)-(p-1) by omega, show (T.K:Int)-p-1 = (T.K:Int)-(p+1) by omega])
        (fun i => by show T.start _ = _; rw [← start_right g]; congr 1; omega) (col_white g (by omega))
        (fun s hs => by show T.world s _ = _; rw [← ih s hs (T.m+T.K+1) (by omega)]; congr 1; omega) (by omega)
      rw [east, answer g (by omega) g.east t big, ← a]; show T.world _ _ = T.world _ _; congr 1; omega
    cases t with
    | zero => exact g.first i hi
    | succ t =>
      obtain ⟨i, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      rw [inner (by omega) (by omega), col_step g t (by omega), ← ih t (by omega) i (by omega), ← ih t (by omega) (i+1) (by omega), ← ih t (by omega) (i+2) (by omega)]
      congr 2 <;> omega

/-! ### No other column repeats -/

theorem rules_left (p : Int) (l a b : Bool) : T.rules p l a b = xor l (T.rules p false a b) := by
  unfold rules; split
  · show xor l (a || b) = xor l (xor false (a || b)); rw [Bool.false_xor]
  · rw [Bool.false_xor]

/-- the leftmost black cell moves to the left at every tick -/
theorem edge {e : Int} (black : T.start e = true) (white : ∀ p, p < e → T.start p = false) (t : Nat) :
    T.world t (e-t) = true ∧ ∀ p, p < e-t → T.world t p = false := by
  induction t with
  | zero => exact ⟨by show T.start _ = _; rw [← black]; congr 1; omega, fun p hp => white p (by omega)⟩
  | succ t ih =>
    have step : ∀ p, T.world (t+1) p = T.rules p (T.world t (p-1)) (T.world t p) (T.world t (p+1)) := fun p => rfl
    refine ⟨?_, fun p hp => ?_⟩
    · rw [step, ih.2 _ (by omega), ih.2 _ (by omega), show e-((t+1 : Nat):Int)+1 = e-t by omega, ih.1]; unfold rules; split <;> rfl
    · rw [step, ih.2 _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega)]; unfold rules; split <;> rfl

theorem one_column {e : Int} (black : T.start e = true) (white : ∀ p, p < e → T.start p = false) {j k : Int} (hjk : j ≠ k)
    (hj : EventuallyPeriodic fun t => T.world t j) (hk : EventuallyPeriodic fun t => T.world t k) : False := by
  have order : ∀ j k : Int, j < k → (EventuallyPeriodic fun t => T.world t j) → (EventuallyPeriodic fun t => T.world t k) → False := fun j k hjk h0 h1 =>
    jen hjk (F := T.rules) (fun _ _ _ => rfl) (fun p _ l a b => rules_left p l a b) (edge black white) h0 h1
  rcases Int.lt_or_gt_of_ne hjk with l | l
  · exact order j k l hj hk
  · exact order k j l hk hj

end Table

/-! ## The examples -/

/-- Rule 30 at the cells `-8, …, 2` -/
def eleven : Table where
  n := 3
  m := 8
  K := 2
  cells := [-10, -9, -6, -4, 3, 4]
  a := [[-7, -5, -3, 7], [-6, -1, 6, 7], [-5, -4, -2, -1, 0, 1, 5, 6], [-4, -3, -1, 4, 5, 7], [-3, -1, 1, 2, 4, 5], [-2, 1, 2, 3, 4, 7], [-1, 0, 1, 3, 6, 7],
    [0, 1, 3, 4, 7], [1, 4, 7], [3, 6, 7], [-1, 3, 4, 5, 7], [-2, 0, 1, 4, 6, 7], [-3, -2, 2, 3, 4, 7]]
  b := [[-8, -7, -5, -4, -3, -1], [-7, -6, -5, -3, -2, -1], [-6, -2], [-5, -1], [-4, -3, -1, 0], [-3, -2, 0], [-2, 1], [-1, 1], [0, 1], [], [-2, -1, 0, 1],
    [-3, -2, 0, 1, 2, 3], [-4, 0]]
  right := [1, 0]
  left := [1, 0]
  fixRight := [-2]
  fixLeft := [-2]

/-- Rule 30 at the cells `-5, …, 0` -/
def six : Table where
  n := 2
  m := 5
  K := 0
  cells := [-3, -1, 1]
  a := [[-3, -1], [-2], [-1, 0, 1], [], [1, 4], [0, 1, 4], [2], [-1, 2, 3]]
  b := [[-4, -3, -1], [-3, -2, -1], [-2], [-1], [0, 1], [1], [], [-2, 1, 2]]
  right := [0]
  left := []
  fixRight := [-1]
  fixLeft := []

/-- Rule 30 at the cells `-2, -1, 0` -/
def three : Table where
  n := 1
  m := 2
  K := 0
  cells := [-1, 6]
  a := [[-1, 1], [0, 1], [0], [1], [-6, -5, -4, -2, 0]]
  b := [[-2, -1], [-1, 0], [0], [], [-7, -5, -3, -1, 0]]
  right := [5, 1]
  left := []
  fixRight := [-6, -5, -3, -2, -1]
  fixLeft := []

theorem eleven_good : eleven.Good 8 2 := by constructor <;> decide +kernel
theorem six_good : six.Good 8 3 := by constructor <;> decide +kernel
theorem three_good : three.Good 8 4 := by constructor <;> decide +kernel

/-- a column with the delays `a` of `h` only is a repeating word -/
theorem plain {n : Nat} {l : List Int} {word : Nat} (e : ∀ r, r < 2^n → (∀ d, d ∈ l → 0 ≤ d ∧ d < (2^n : Nat)) ∧ sum (h n) l (r:Nat) = word.testBit r) (t : Nat) :
    sum (h n) l (t:Int) = word.testBit (t % 2^n) := by
  have pn := Nat.two_pow_pos n
  rw [← (e _ (Nat.mod_lt t pn)).2]
  have m := Nat.mod_lt t pn
  refine sum_two fun d hd => ?_
  have := (e _ m).1 d hd
  generalize hP : 2^n = P at *
  have dm := Nat.div_add_mod t P
  have i : ((t:Int)-d) % (P:Int) = (((t % P : Nat):Int)-d) % (P:Int) := by
    rw [show (t:Int)-d = ((t % P : Nat):Int)-d + (P:Int)*((t/P : Nat):Int) by
      have : ((P * (t/P) + t % P : Nat):Int) = t := by rw [dm]
      rw [Int.natCast_add, Int.natCast_mul] at this; omega, Int.add_mul_emod_self_left]
  unfold h; rw [hP, i]
  by_cases z : (((t % P : Nat):Int)-d) % (P:Int) = 0
  · have : d = ((t % P : Nat):Int) := by
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero z
      have : k = 0 := by
        rcases Int.lt_trichotomy k 0 with l | l | l
        · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show (0:Int) ≤ P by omega); omega
        · exact l
        · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show (0:Int) ≤ P by omega); omega
      rw [this] at hk; omega
    have := Nat.mod_le t P
    rw [decide_eq_true (show 0 ≤ (t:Int)-d by omega), decide_eq_true (show 0 ≤ ((t % P : Nat):Int)-d by omega)]
  · rw [decide_eq_false z, Bool.and_false, Bool.and_false]

theorem eleven_center (t : Nat) : eleven.world t 0 = (0b11001000).testBit (t % 8) := by
  have a := Table.follows eleven_good t 9 (by decide)
  rw [show -(eleven.m:Int)-1+((9:Nat):Int) = 0 from rfl] at a
  rw [a]; show xor (sum (h 3) [3, 6, 7] t) false = _; rw [Bool.xor_false]; exact plain (n := 3) (by decide +kernel) t

theorem six_center (t : Nat) : six.world t 0 = decide (t % 4 = 2) := by
  have a := Table.follows six_good t 6 (by decide)
  rw [show -(six.m:Int)-1+((6:Nat):Int) = 0 from rfl] at a
  rw [a]; show xor (sum (h 2) [2] t) false = _; rw [Bool.xor_false, plain (n := 2) (word := 4) (by decide +kernel) t]
  have : ∀ r, r < 4 → (4).testBit r = decide (r = 2) := by decide
  exact this _ (Nat.mod_lt _ (by decide))

theorem three_center (t : Nat) : three.world t 0 = decide (t % 2 = 1) := by
  have a := Table.follows three_good t 3 (by decide)
  rw [show -(three.m:Int)-1+((3:Nat):Int) = 0 from rfl] at a
  rw [a]; show xor (sum (h 1) [1] t) false = _; rw [Bool.xor_false, plain (n := 1) (word := 2) (by decide +kernel) t]
  have : ∀ r, r < 2 → (2).testBit r = decide (r = 1) := by decide
  exact this _ (Nat.mod_lt _ (by decide))

/-- A plain world: Rule 30 at the cells `lo, …, hi`, Rule 90 at every other cell, the black cells of `start` at tick `0`. -/
structure Plain (lo hi : Int) (start : List Int) (x : Nat → Int → Bool) : Prop where
  first : ∀ p, x 0 p = decide (p ∈ start)
  inside : ∀ t p, lo ≤ p → p ≤ hi → x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))
  outside : ∀ t p, p < lo ∨ hi < p → x (t+1) p = xor (x t (p-1)) (x t (p+1))

theorem Table.plain_world (T : Table) : Plain (-(T.m:Int)) T.K T.cells T.world :=
  ⟨fun _ => rfl, fun _ _ h0 h1 => Table.inner h0 h1, fun _ _ h => Table.outer h⟩

/-- a plain world is determined by its first row -/
theorem Plain.unique {lo hi : Int} {start : List Int} {x y : Nat → Int → Bool} (hx : Plain lo hi start x) (hy : Plain lo hi start y) (t : Nat) : ∀ p, x t p = y t p := by
  induction t with
  | zero => intro p; rw [hx.first, hy.first]
  | succ t ih =>
    intro p
    by_cases i : lo ≤ p ∧ p ≤ hi
    · rw [hx.inside t p i.1 i.2, hy.inside t p i.1 i.2, ih, ih, ih]
    · rw [hx.outside t p (by omega), hy.outside t p (by omega), ih, ih]

/-- **Eleven cells of Rule 30, Rule 90 at every other cell, six black cells at the start: the center is `00010011` again and again, from tick `0` on.** -/
theorem plain_window {x : Nat → Int → Bool} (hx : Plain (-8) 2 [-10, -9, -6, -4, 3, 4] x) (t : Nat) :
    x t 0 = [false, false, false, true, false, false, true, true].getD (t % 8) false := by
  rw [hx.unique eleven.plain_world t 0, eleven_center]
  have : ∀ r, r < 8 → (0b11001000).testBit r = [false, false, false, true, false, false, true, true].getD r false := by decide
  exact this _ (Nat.mod_lt _ (by decide))

/-- **The center is the only column of this world that is eventually periodic.** -/
theorem only_center {x : Nat → Int → Bool} (hx : Plain (-8) 2 [-10, -9, -6, -4, 3, 4] x) (p : Int) : EventuallyPeriodic (fun t => x t p) ↔ p = 0 := by
  have e : ∀ p, (fun t => x t p) = fun t => eleven.world t p := fun p => funext fun t => hx.unique eleven.plain_world t p
  have c : EventuallyPeriodic fun t => eleven.world t 0 :=
    ⟨0, 8, by decide, fun t _ => by show eleven.world _ 0 = eleven.world _ 0; rw [eleven_center, eleven_center, Nat.add_mod_right]⟩
  rw [e]
  refine ⟨fun hp => Classical.byContradiction fun n => ?_, fun z => by rw [z]; exact c⟩
  refine Table.one_column (T := eleven) (e := -10) (by decide) (fun q hq => decide_eq_false fun m => ?_) n hp c
  have : ∀ d, d ∈ eleven.cells → -10 ≤ d := by decide
  have := this q m; omega

/-- Rule 30 at the cells `-5, …, 0` only, three black cells at the start: the center is `0010` again and again. -/
theorem six_cells {x : Nat → Int → Bool} (hx : Plain (-5) 0 [-3, -1, 1] x) (t : Nat) : x t 0 = decide (t % 4 = 2) := by
  rw [hx.unique six.plain_world t 0]; exact six_center t

/-- Rule 30 at the cells `-2, -1, 0` only, two black cells at the start: the center is `01` again and again. -/
theorem three_cells {x : Nat → Int → Bool} (hx : Plain (-2) 0 [-1, 6] x) (t : Nat) : x t 0 = decide (t % 2 = 1) := by
  rw [hx.unique three.plain_world t 0]; exact three_center t

end Ruliology.CellularAutomata.Rule30PlainWindow
