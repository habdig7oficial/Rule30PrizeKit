module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30UndisturbedStarts

/-!
# One coin per cell at a thin set of cells, and no column repeats

A small addition to `Rule30ThinSet`. Every cell has one fixed rule for all time. The first row is any row with a leftmost black cell `e`, for example one black cell. Left of `e`
some cells `e - A 0`, `e - A 1`, …, no two of them neighbors, toss one fair coin each before the start: Rule 30 or Rule 150. All other cells of the line follow Rule 30.

* `almost_every`: for almost every outcome of the coins no column at all is eventually periodic. `center` is the case of one black cell and the center column.
* `first_coins`: in every column `p` from cell `e - A 0` on, the first `n` coins and the first `n` colors at the ticks `arrival A e p i` determine each other, for every `n`. So these
  colors are fair and independent coins too. For one black cell these are the ticks `2 A i + 1` of the center (`center_first`).
* `every_pattern`, `center_shows`: every whole sequence of colors at these ticks comes from one and only one outcome.
* `all_rule30`: if all coins show Rule 30, this is Rule 30 from one black cell.

The set can be as thin as one wants. In place of Rule 150 any rule works that adds the left neighbor, agrees with Rule 30 at white cells and differs from it at a black cell with a
black right neighbor (`Other`), for example Rule 210.

**The proof.** The leftmost black cell moves left by one cell per tick. When it reaches the cell of coin `i`, this cell and its right neighbor are black, the only case in which the
two rules differ. So the coin changes the next color there for certain (`flip`). No earlier color depends on it (`same`), and the change moves right by one cell per tick, because
every rule here adds the left neighbor. A repeating column is known from finitely many colors, so it leaves only few outcomes for the first `n` coins.

**Related modules.** The main step is already in `Rule30ThinSet` (`flip`), which uses it for the opposite purpose: with a well chosen outcome, and with the right half left open, the center can repeat. In
`Rule30AlmostEveryLeft` and `Rule30UndisturbedStarts` the coins choose the first row, and nothing is said about one black cell. `NullCoins` is from there: sets of outcomes that are
covered by finite lists of words of arbitrarily small total weight; that this means probability zero is not formalized.

**Limits.** A single outcome may always be an exception, and Rule 30 itself is a single outcome. Nothing here decides Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RuleCoins

open Rule30Jen (EventuallyPeriodic allLists mem_allLists length_allLists)
open Rule30AlmostEveryLeft (firstCells flat_le)
open Rule30Realization (seed)
open Rule30UndisturbedStarts (NullCoins)

/-- What a cell adds to its left neighbor: Rule 30, or the other rule `g` if `d`. -/
def add (g : Bool → Bool → Bool) (d a b : Bool) : Bool := if d then g a b else a || b

/-- Rows from the first row `x`, one fixed rule per cell: cell `p` follows `g` if `D p`, else Rule 30. -/
def run (g : Bool → Bool → Bool) (D x : Int → Bool) : Nat → Int → Bool
  | 0, p => x p
  | t+1, p => xor (run g D x t (p-1)) (add g (D p) (run g D x t p) (run g D x t (p+1)))

/-- The coin `w j` lies at cell `e - A j`. All other cells follow Rule 30. -/
def coins (A : Nat → Nat) (e : Int) (w : Nat → Bool) (p : Int) : Bool :=
  (List.range ((e-p).toNat+1)).any fun j => decide (e - A j = p) && w j

/-- The coins lie left of the leftmost black cell and do not touch each other. -/
structure Apart (A : Nat → Nat) : Prop where
  first : 1 ≤ A 0
  gap : ∀ j, A j + 2 ≤ A (j+1)

/-- The other rule agrees with Rule 30 at white cells and differs from it at a black cell with a black right neighbor. Rules 150 and 210 are of this kind. -/
structure Other (g : Bool → Bool → Bool) : Prop where
  white : ∀ b, g false b = b
  black : g true true = false

theorem other_150 : Other xor := ⟨by decide, by decide⟩
theorem other_210 : Other fun a b => !a && b := ⟨by decide, by decide⟩

variable {g : Bool → Bool → Bool} {A : Nat → Nat} {e : Int} {x : Int → Bool} {v w : Nat → Bool}

theorem Apart.lt (h : Apart A) {i j : Nat} (hij : i < j) : A i + 2 ≤ A j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := h.gap j
    by_cases e : i = j
    · subst e; exact this
    · have := ih (by omega); omega

theorem Apart.le (h : Apart A) : ∀ j, j < A j
  | 0 => h.first
  | j+1 => by have := h.le j; have := h.gap j; omega

theorem coins_iff (h : Apart A) {p : Int} : coins A e w p = true ↔ ∃ j, e - A j = p ∧ w j = true := by
  simp only [coins, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, -, h1, h2⟩; exact ⟨j, h1, h2⟩
  · rintro ⟨j, h1, h2⟩
    have := h.le j
    exact ⟨j, by omega, h1, h2⟩

theorem coins_at (h : Apart A) (i : Nat) : coins A e w (e - A i) = w i := by
  rw [Bool.eq_iff_iff, coins_iff h]
  constructor
  · rintro ⟨j, h1, h2⟩
    have : j = i := by
      rcases Nat.lt_trichotomy i j with c | c | c
      · have := h.lt c; omega
      · exact c.symm
      · have := h.lt c; omega
    exact this ▸ h2
  · exact fun h2 => ⟨i, rfl, h2⟩

/-- the right neighbor of a coin has no coin -/
theorem coins_beside (h : Apart A) (i : Nat) : coins A e w (e - A i + 1) = false := by
  rw [Bool.eq_false_iff]
  intro c
  obtain ⟨j, h1, -⟩ := (coins_iff h).1 c
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := h.lt c; omega
  · subst c; omega
  · have := h.lt c; omega

/-- coins that agree before number `i` give the same rules right of cell `e - A i` -/
theorem coins_same (h : Apart A) {i : Nat} (hi : ∀ j, j < i → v j = w j) {p : Int} (hp : e - A i < p) : coins A e v p = coins A e w p := by
  rw [Bool.eq_iff_iff, coins_iff h, coins_iff h]
  have key : ∀ j, e - A j = p → j < i := fun j hj => by
    rcases Nat.lt_trichotomy i j with c | c | c
    · have := h.lt c; omega
    · subst c; omega
    · exact c
  constructor
  · rintro ⟨j, h1, h2⟩; exact ⟨j, h1, by rw [← hi j (key j h1)]; exact h2⟩
  · rintro ⟨j, h1, h2⟩; exact ⟨j, h1, by rw [hi j (key j h1)]; exact h2⟩

theorem add_white (o : Other g) (d b : Bool) : add g d false b = b := by cases d <;> simp [add, o.white]

section
variable {D : Int → Bool} (o : Other g) (left : ∀ p, p < e → x p = false) (start : x e = true)
include o left

theorem before : ∀ (t : Nat) (p : Int), p < e - t → run g D x t p = false
  | 0, p, h => left p (by omega)
  | t+1, p, h => by
    rw [run, before t (p-1) (by omega), before t p (by omega), before t (p+1) (by omega), add_white o]; rfl

include start

/-- the leftmost black cell moves left by one cell in every tick -/
theorem edge : ∀ t : Nat, run g D x t (e-t) = true
  | 0 => by rw [show e - ((0:Nat):Int) = e by omega]; exact start
  | t+1 => by
    rw [run, before o left t _ (by omega), before o left t (e-(t+1:Nat)) (by omega), add_white o,
      show e - ((t+1:Nat):Int) + 1 = e - t by omega, edge t]; rfl

/-- the cell right of it is black too, if it follows Rule 30 -/
theorem second (t : Nat) (h : D (e-(t+1:Nat)+1) = false) : run g D x (t+1) (e-(t+1:Nat)+1) = true := by
  rw [run, before o left t _ (by omega), h, show e - ((t+1:Nat):Int) + 1 = e - t by omega, edge o left start t]; simp [add]
end

/-- **Before.** Coins that agree before number `i` give the same colors until the news from cell `e - A i` arrives. -/
theorem same (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) {i : Nat} (hi : ∀ j, j < i → v j = w j) :
    ∀ (t : Nat) (p : Int), (t ≤ A i ∨ (t:Int) - A i ≤ p - (e - A i)) → run g (coins A e v) x t p = run g (coins A e w) x t p
  | 0, _, _ => rfl
  | t+1, p, c => by
    rw [run, run, same o h left hi t (p-1) (by omega), same o h left hi t p (by omega), same o h left hi t (p+1) (by omega)]
    by_cases hp : e - A i < p
    · rw [coins_same h hi hp]
    · rw [before o left t p (by omega), add_white o, add_white o]

/-- **Arrival.** There the color changes for certain. -/
theorem flip (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) (start : x e = true) {i : Nat}
    (hi : ∀ j, j < i → v j = w j) (d : v i = !w i) :
    ∀ m : Nat, run g (coins A e v) x (A i+1+m) (e - A i + m) = !run g (coins A e w) x (A i+1+m) (e - A i + m)
  | 0 => by
    have pos := h.le i
    obtain ⟨a, ha⟩ : ∃ a, A i = a+1 := ⟨A i - 1, by omega⟩
    have s : ∀ u, run g (coins A e u) x (A i) (e - A i + 1) = true := fun u => by
      have := second (D := coins A e u) o left start a (by rw [← ha]; exact coins_beside h i)
      rwa [← ha] at this
    have b : ∀ u, run g (coins A e u) x (A i) (e - A i - 1) = false := fun u => before o left _ _ (by omega)
    have c : ∀ u, run g (coins A e u) x (A i) (e - A i) = true := fun u => edge o left start _
    rw [Nat.add_zero, show e - (A i:Int) + ((0:Nat):Int) = e - A i by omega, run, run, b, b, c, c, s, s, coins_at h, coins_at h, d]
    cases w i <;> simp [add, o.black]
  | m+1 => by
    have ih := flip o h left start hi d m
    rw [show A i+1+(m+1) = A i+1+m+1 by omega, run, run, show e - (A i:Int) + ((m+1:Nat):Int) - 1 = e - A i + m by omega, ih,
      same o h left hi _ (e - A i + (m+1:Nat)) (by omega), same o h left hi _ (e - A i + (m+1:Nat) + 1) (by omega), coins_same h hi (by omega), Bool.not_xor]

/-- the tick at which coin `i` arrives in column `p` -/
def arrival (A : Nat → Nat) (e p : Int) (i : Nat) : Nat := A i + 1 + (p - (e - A i)).toNat

theorem flip_at (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) (start : x e = true) {i : Nat}
    (hi : ∀ j, j < i → v j = w j) (d : v i ≠ w i) {p : Int} (hp : e - A i ≤ p) :
    run g (coins A e v) x (arrival A e p i) p ≠ run g (coins A e w) x (arrival A e p i) p := by
  have := flip o h left start hi (by revert d; cases v i <;> cases w i <;> simp) (p - (e - A i)).toNat
  rw [show e - (A i:Int) + ((p - (e - A i)).toNat : Int) = p by omega] at this
  rw [arrival, this]; simp

/-- a statement holds for all numbers, or there is a first number for which it fails -/
private theorem first_difference (P : Nat → Prop) : (∀ n, P n) ∨ ∃ i, ¬ P i ∧ ∀ j, j < i → P j := by
  by_cases h : ∀ n, P n
  · exact .inl h
  · obtain ⟨n, hn⟩ := Classical.not_forall.1 h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases c : ∀ j, j < n → P j
      · exact .inr ⟨n, hn, c⟩
      · obtain ⟨j, hj⟩ := Classical.not_forall.1 c
        obtain ⟨hj, no⟩ := Classical.not_imp.1 hj
        exact ih j hj no

/-- two outcomes that agree in the first `k` coins and in the colors of a column at the arrival ticks are equal -/
theorem determined (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) (start : x e = true) {p : Int} {k : Nat} (hk : e - A k ≤ p)
    (low : ∀ j, j < k → v j = w j) (eq : ∀ i, run g (coins A e v) x (arrival A e p i) p = run g (coins A e w) x (arrival A e p i) p) : v = w := by
  rcases first_difference fun n => v n = w n with all | ⟨i, no, c⟩
  · exact funext all
  · by_cases ik : i < k
    · exact absurd (low i ik) no
    · refine absurd (eq i) (flip_at o h left start c no ?_)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt ik) with c | c
      · subst c; exact hk
      · have := h.lt c; omega

/-! ### Every pattern -/

/-- the first `i` coins that make the readings equal to `s` -/
def pick (g : Bool → Bool → Bool) (A : Nat → Nat) (e : Int) (x : Int → Bool) (p : Int) (s : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | i+1, j => if j = i then xor (s i) (run g (coins A e (pick g A e x p s i)) x (arrival A e p i) p) else pick g A e x p s i j

theorem pick_late {p : Int} {s : Nat → Bool} : ∀ {i j : Nat}, i ≤ j → pick g A e x p s i j = false
  | 0, _, _ => rfl
  | i+1, j, h => by rw [pick, ite_eq_right (by omega), pick_late (by omega)]

theorem pick_early {p : Int} {s : Nat → Bool} {j : Nat} : ∀ {i : Nat}, j < i → pick g A e x p s i j = pick g A e x p s (j+1) j
  | i+1, h => by
    by_cases c : j = i
    · subst c; rfl
    · rw [pick, ite_eq_right c, pick_early (by omega)]

/-- the chosen coins do give the colors `s` -/
theorem reach (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) (start : x e = true) {p : Int} (hp : e - A 0 ≤ p) (s : Nat → Bool) (i : Nat) :
    run g (coins A e fun j => pick g A e x p s (j+1) j) x (arrival A e p i) p = s i := by
  generalize hw : (fun j => pick g A e x p s (j+1) j) = w
  generalize hz : pick g A e x p s i = z
  have low : ∀ j, j < i → w j = z j := fun j hj => by rw [← hw, ← hz]; exact (pick_early hj).symm
  have hi : e - A i ≤ p := by
    rcases Nat.eq_zero_or_pos i with c | c
    · subst c; exact hp
    · have := h.lt c; omega
  have wi : w i = xor (s i) (run g (coins A e z) x (arrival A e p i) p) := by rw [← hw, ← hz]; simp [pick]
  have zi : z i = false := by rw [← hz]; exact pick_late (Nat.le_refl i)
  by_cases c : w i = z i
  · have eq := same (x := x) o h left (i := i+1) (v := w) (w := z) (fun j hj => by
      by_cases ji : j = i
      · subst ji; exact c
      · exact low j (by omega)) (arrival A e p i) p (by have := h.gap i; simp only [arrival]; omega)
    rw [c, zi] at wi
    rw [eq]; revert wi
    generalize run g (coins A e z) x (arrival A e p i) p = b
    cases s i <;> cases b <;> simp
  · have ne := flip_at o h left start low c hi
    rw [zi, wi] at c
    revert ne c
    generalize run g (coins A e z) x (arrival A e p i) p = b
    generalize run g (coins A e w) x (arrival A e p i) p = b'
    cases s i <;> cases b <;> cases b' <;> simp

theorem reached (h : Apart A) {p : Int} (hp : e - A 0 ≤ p) (i : Nat) : e - A i ≤ p := by
  rcases Nat.eq_zero_or_pos i with c | c
  · subst c; exact hp
  · have := h.lt c; omega

/-- **The first `n` coins and the first `n` readings determine each other**, for every `n`, in every column from the first coin on. So among the `2 ^ n` outcomes of the first `n`
coins every word of `n` readings occurs exactly once: fair independent coins give fair independent readings. -/
theorem first_coins (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) (start : x e = true) {p : Int} (hp : e - A 0 ≤ p) (v w : Nat → Bool) (n : Nat) :
    (∀ i, i < n → v i = w i) ↔ ∀ i, i < n → run g (coins A e v) x (arrival A e p i) p = run g (coins A e w) x (arrival A e p i) p := by
  constructor
  · intro c i hi
    exact same o h left (i := i+1) (fun j hj => c j (by omega)) _ p (by have := h.gap i; have := reached (e := e) h hp i; simp only [arrival]; omega)
  · intro c i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      refine Classical.byContradiction fun no => ?_
      exact flip_at o h left start (fun j hj => ih j hj (by omega)) no (reached h hp i) (c i hi)

/-- **One coin, one reading.** Every sequence of colors at the arrival ticks comes from one and only one sequence of coins. -/
theorem every_pattern (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) (start : x e = true) {p : Int} (hp : e - A 0 ≤ p) (s : Nat → Bool) :
    ∃ w, (∀ i, run g (coins A e w) x (arrival A e p i) p = s i) ∧ ∀ v, (∀ i, run g (coins A e v) x (arrival A e p i) p = s i) → v = w :=
  ⟨_, reach o h left start hp s, fun v hv => funext fun i =>
    (first_coins o h left start hp v (fun j => pick g A e x p s (j+1) j) (i+1)).2 (fun j _ => by rw [hv j, reach o h left start hp s j]) i (by omega)⟩

/-! ### Almost every choice of the coins -/

/-- a sequence that repeats is known from its beginning -/
private theorem periodic_known {f f' : Nat → Bool} {S P : Nat} (hP : 0 < P) (hS : P ≤ S) (r : ∀ t, S ≤ t → f (t+P) = f t) (r' : ∀ t, S ≤ t → f' (t+P) = f' t)
    (h : ∀ t, t < 2*S → f t = f' t) (t : Nat) : f t = f' t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases c : t < 2*S
    · exact h t c
    · have a := r (t-P) (by omega)
      have b := r' (t-P) (by omega)
      rw [show t-P+P = t by omega] at a b
      rw [a, b]; exact ih _ (by omega)

private theorem firstCells_eq {f f' : Nat → Bool} {n : Nat} : firstCells f n = firstCells f' n ↔ ∀ i, i < n → f i = f' i := by
  simp [firstCells, List.map_inj_left]

/-- the coin sequences that make column `p` repeat with period `P` from tick `S` on -/
def Bad (g : Bool → Bool → Bool) (A : Nat → Nat) (e : Int) (x : Int → Bool) (S : Nat) (p : Int) (P : Nat) (w : Nat → Bool) : Prop :=
  0 < P ∧ P ≤ S ∧ ∀ t, S ≤ t → run g (coins A e w) x (t+P) p = run g (coins A e w) x t p

open Classical in
/-- the first `n` coins of the one bad sequence with these first coins `u` and these first colors `c`, if there is one -/
noncomputable def word (g : Bool → Bool → Bool) (A : Nat → Nat) (e : Int) (x : Int → Bool) (S n : Nat) (p : Int) (P : Nat) (u c : List Bool) : List (List Bool) :=
  if h : ∃ w, Bad g A e x S p P w ∧ firstCells w u.length = u ∧ firstCells (fun t => run g (coins A e w) x t p) c.length = c then [firstCells (Classical.choose h) n] else []

theorem word_length (S n : Nat) (p : Int) (P : Nat) (u c : List Bool) : (word g A e x S n p P u c).length ≤ 1 := by
  unfold word; split <;> simp

theorem mem_word (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) (start : x e = true) {S k : Nat} (n : Nat) {p : Int} {P : Nat} (hk : e - A k ≤ p)
    (bad : Bad g A e x S p P w) : firstCells w n ∈ word g A e x S n p P (firstCells w k) (firstCells (fun t => run g (coins A e w) x t p) (2*S)) := by
  have len : ∀ (f : Nat → Bool) m, (firstCells f m).length = m := by simp [firstCells]
  have ex : ∃ v, Bad g A e x S p P v ∧ firstCells v (firstCells w k).length = firstCells w k ∧
      firstCells (fun t => run g (coins A e v) x t p) (firstCells (fun t => run g (coins A e w) x t p) (2*S)).length =
        firstCells (fun t => run g (coins A e w) x t p) (2*S) := ⟨w, bad, by rw [len], by rw [len]⟩
  unfold word
  rw [dite_eq_left ex]
  have spec := Classical.choose_spec ex
  generalize Classical.choose ex = v at spec ⊢
  obtain ⟨b, h1, h2⟩ := spec
  rw [len] at h1 h2
  have : v = w := determined o h left start hk (firstCells_eq.1 h1) fun i =>
    periodic_known (f := fun t => run g (coins A e v) x t p) (f' := fun t => run g (coins A e w) x t p) b.1 b.2.1 b.2.2 bad.2.2 (firstCells_eq.1 h2) _
  rw [this]; simp

/-- **For almost every choice of the coins no column at all is eventually periodic.** The first row is any row with a leftmost black cell, finite or infinite to the right. -/
theorem almost_every (o : Other g) (h : Apart A) (left : ∀ p, p < e → x p = false) (start : x e = true) :
    NullCoins fun w => ∃ p, EventuallyPeriodic fun t => run g (coins A e w) x t p := by
  intro m
  let k := fun s : Nat => (e + s).toNat
  let n := fun s : Nat => k s + 2*s + (2*s+1) + (s+1) + (s+1+m)
  refine ⟨n, fun s => (List.range (2*s+1)).flatMap fun a : Nat => (List.range (s+1)).flatMap fun P => (allLists (k s)).flatMap fun u =>
    (allLists (2*s)).flatMap fun c => word g A e x s (n s) ((a:Int) - s) P u c, fun s => ?_, ?_⟩
  · have l1 : ∀ a P u, ((allLists (2*s)).flatMap fun c => word g A e x s (n s) a P u c).length ≤ 2^(2*s) := fun a P u => by
      have := flat_le (allLists (2*s)) (fun c => word g A e x s (n s) a P u c) 1 fun c _ => word_length ..
      rwa [length_allLists, Nat.mul_one] at this
    have l2 : ∀ a P, ((allLists (k s)).flatMap fun u => (allLists (2*s)).flatMap fun c => word g A e x s (n s) a P u c).length ≤ 2^k s * 2^(2*s) := fun a P => by
      have := flat_le (allLists (k s)) (fun u => (allLists (2*s)).flatMap fun c => word g A e x s (n s) a P u c) _ fun u _ => l1 a P u
      rwa [length_allLists] at this
    have l3 := flat_le (List.range (2*s+1)) (fun a : Nat => (List.range (s+1)).flatMap fun P => (allLists (k s)).flatMap fun u =>
      (allLists (2*s)).flatMap fun c => word g A e x s (n s) ((a:Int) - s) P u c) ((s+1) * (2^k s * 2^(2*s))) fun a _ => by
        have := flat_le (List.range (s+1)) (fun P => (allLists (k s)).flatMap fun u => (allLists (2*s)).flatMap fun c => word g A e x s (n s) ((a:Int) - s) P u c) _
          fun P _ => l2 ((a:Int) - s) P
        rwa [List.length_range] at this
    rw [List.length_range] at l3
    have a1 : 2*s+1 ≤ 2^(2*s+1) := Nat.le_of_lt Nat.lt_two_pow_self
    have a2 : s+1 ≤ 2^(s+1) := Nat.le_of_lt Nat.lt_two_pow_self
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans l3 (Nat.mul_le_mul a1 (Nat.mul_le_mul_right _ a2)))) (Nat.le_of_eq ?_)
    simp only [← Nat.pow_add, n]
    congr 1; omega
  · rintro w ⟨p, T, P, hP, per⟩
    generalize hs : T + p.natAbs + P = s
    refine ⟨s, ?_⟩
    have hk : e - A (k s) ≤ p := by have := h.le (k s); simp only [k] at this ⊢; omega
    refine List.mem_flatMap.2 ⟨(p+s).toNat, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨P, List.mem_range.2 (by omega), List.mem_flatMap.2
      ⟨firstCells w (k s), ?_, List.mem_flatMap.2 ⟨firstCells (fun t => run g (coins A e w) x t p) (2*s), ?_, ?_⟩⟩⟩⟩
    · simpa [firstCells] using mem_allLists (firstCells w (k s))
    · simpa [firstCells] using mem_allLists (firstCells (fun t => run g (coins A e w) x t p) (2*s))
    · rw [show (((p+s).toNat : Nat) : Int) - s = p by omega]
      exact mem_word o h left start (n s) hk ⟨hP, by omega, fun t ht => per t (by omega)⟩

/-! ### One black cell -/

/-- **From one black cell.** Every cell follows Rule 30 for ever, except that each cell `-A j` tosses one coin before the start: Rule 30 or Rule 150. For almost every outcome the
center is not eventually periodic. -/
theorem center (h : Apart A) : NullCoins fun w => EventuallyPeriodic fun t => run xor (coins A 0 w) seed t 0 := fun m => by
  obtain ⟨N, W, small, all⟩ := almost_every other_150 h (x := seed) (e := 0) (fun p hp => by simp [seed]; omega) (by simp [seed]) m
  exact ⟨N, W, small, fun w hw => all w ⟨0, hw⟩⟩

private theorem center_tick (i : Nat) : arrival A 0 0 i = 2 * A i + 1 := by simp only [arrival]; omega

/-- **The center shows fair coins.** The first `n` coins and the first `n` colors of the center at the ticks `2 A i + 1` determine each other, for every `n`. -/
theorem center_first (h : Apart A) (v w : Nat → Bool) (n : Nat) :
    (∀ i, i < n → v i = w i) ↔ ∀ i, i < n → run xor (coins A 0 v) seed (2 * A i + 1) 0 = run xor (coins A 0 w) seed (2 * A i + 1) 0 := by
  have := first_coins other_150 h (x := seed) (e := 0) (p := 0) (fun p hp => by simp [seed]; omega) (by simp [seed]) (by omega) v w n
  simpa only [center_tick] using this

/-- Every sequence of colors at these ticks of the center comes from one and only one outcome. -/
theorem center_shows (h : Apart A) (s : Nat → Bool) :
    ∃ w, (∀ i, run xor (coins A 0 w) seed (2 * A i + 1) 0 = s i) ∧ ∀ v, (∀ i, run xor (coins A 0 v) seed (2 * A i + 1) 0 = s i) → v = w := by
  have := every_pattern other_150 h (x := seed) (e := 0) (p := 0) (fun p hp => by simp [seed]; omega) (by simp [seed]) (by omega) s
  simpa only [center_tick] using this

/-- If all coins show Rule 30, this is Rule 30 itself. -/
theorem all_rule30 : ∀ (t : Nat) (p : Int), run g (coins A 0 fun _ => false) seed t p = Rule30Jen.cell t p
  | 0, p => by simp [run, seed, Rule30Jen.cell]
  | t+1, p => by
    have c : coins A 0 (fun _ => false) p = false := by simp [coins]
    rw [run, c, all_rule30 t, all_rule30 t, all_rule30 t]; simp [add, Rule30Jen.cell, Rule30Jen.rule]

end Ruliology.CellularAutomata.Rule30RuleCoins
