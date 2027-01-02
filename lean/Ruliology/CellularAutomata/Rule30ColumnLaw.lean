module

public import Ruliology.CellularAutomata.Rule30CABarriers

/-!
# A conserved score of neighboring columns for Rules 90 and 150, and what Rule 30 adds to it

Every cell has one fixed rule for all time, and every rule here adds the left neighbor. Write the history of a column as its colors at the ticks `0, 1, 2, …`. For two neighboring
columns, `b` on the right and `a` on the left, the *score* at index `i` is the parity of `a i + b i` plus the number of pairs of ticks `j, k` with `j + k = 2 i` or `j + k = 2 i + 1`
at which `a j` and `b k` are black.

* `change`: passing to the next pair of columns on the left, Rules 90 and 150 leave the score as it is. Rules 30 and 210 add `extra`, which only involves the ticks at which a cell
  and its right neighbor are both black. `rule30` is the case of Rule 30, for any world and any cell that starts white.
* `beside`: an exact description. A left half that starts white, with Rule 90 or Rule 150 at each cell, can show `a` beside `b` if and only if `a` turns black first one tick after `b`
  and the score is zero at every index. The arrangement is then the only one (`unique`).
* `center_law`: the center follows Rule 30 and starts black, the left half is as above, the right half shows any colors. For a given center the law is *linear* in the colors that the
  center sees on its right. So one linear system speaks about all arrangements on the left and all right halves at once. `not_black` is a first example: no such center is black from
  some tick on.
* `sum_of_two`: in such a world, for every `i` one of the ticks `i`, `2 i + 1`, `2 i + 2` of the center is white, or `2 i` or `2 i + 1` is the sum of two white ticks.
* `white_count`: so the center has at least about `√T` white ticks up to tick `T`.
* `repeating`: if the center repeats with period `P`, has `r` white ticks per period and `s` white ticks before the repetition starts, then `P ≤ r (r + 2 s + 4)`. So patterns with few
  white ticks need a late start. This does not exclude them altogether: repetitions with few white ticks were found by computer up to a finite time.

**The proof** of `change` is one line with power series over two elements: the product of a history with itself has the colors of the history at the even places and zero at the odd places.
For the converse the rule of each cell is read off from one color, and the score gives the next black edge.

**What is known.** If `b` is black at tick `0` only, the condition is the recurrence `s (2 i + 1) = s (2 i) + s i` of M. Z. Wang and J. L. Massey (1986) for sequences with a perfect
linear complexity profile, that is, for continued fractions whose partial quotients all have degree one. That finite Rule 90/150 arrays belong to such continued fractions is also known.

**Limits.** For Rule 30 the score is not conserved, and the sum of all `extra` terms is not controlled here. Nothing here decides Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ColumnLaw

open Rule30CABarriers (xorSum xorSum_congr xorSum_false xorSum_xor xorSum_rev xorSum_succ_shift xorSum_single)

/-! ## Products of two histories -/

/-- Parity of the pairs of ticks with sum `m` at which `a` and `b` are black. -/
def conv (a b : Nat → Bool) (m : Nat) : Bool := xorSum (m+1) fun j => a j && b (m-j)

theorem conv_comm (a b : Nat → Bool) (m : Nat) : conv a b m = conv b a m := by
  unfold conv
  rw [← xorSum_rev]
  exact xorSum_congr _ _ _ fun j hj => by rw [show m+1-1-j = m-j by omega, show m-(m-j) = j by omega, Bool.and_comm]

theorem conv_xor (a a' b : Nat → Bool) (m : Nat) :
    conv (fun t => xor (a t) (a' t)) b m = xor (conv a b m) (conv a' b m) := by
  unfold conv
  rw [← xorSum_xor]
  exact xorSum_congr _ _ _ fun j _ => by rw [Bool.and_xor_distrib_right]

theorem conv_scale (k : Bool) (a b : Nat → Bool) (m : Nat) : conv (fun t => k && a t) b m = (k && conv a b m) := by
  cases k
  · unfold conv; simpa using xorSum_false (m+1)
  · simp only [Bool.true_and]

theorem palindrome : ∀ (n : Nat) (f : Nat → Bool), (∀ j, j < n → f j = f (n-1-j)) →
    xorSum n f = (decide (n % 2 = 1) && f (n/2))
  | 0, _, _ => rfl
  | 1, f, _ => by simp [xorSum]
  | n+2, f, h => by
    have ih := palindrome n (fun j => f (j+1)) fun j hj => by
      show f (j+1) = f (n-1-j+1)
      rw [h (j+1) (by omega)]; congr 1; omega
    have e : f 0 = f (n+1) := h 0 (by omega)
    rw [xorSum_succ_shift]
    show xor (f 0) (xor (xorSum n fun j => f (j+1)) (f (n+1))) = _
    rw [ih, e, show (n+2)%2 = n%2 by omega, show (n+2)/2 = n/2+1 by omega]
    cases f (n+1) <;> simp

theorem conv_self_even (a : Nat → Bool) (i : Nat) : conv a a (2*i) = a i := by
  unfold conv
  rw [palindrome _ _ fun j hj => by rw [show 2*i-(2*i+1-1-j) = j by omega, show 2*i+1-1-j = 2*i-j by omega, Bool.and_comm]]
  rw [show (2*i+1)/2 = i by omega, show 2*i-i = i by omega]; simp

theorem conv_self_odd (a : Nat → Bool) (i : Nat) : conv a a (2*i+1) = false := by
  unfold conv
  rw [palindrome _ _ fun j hj => by rw [show 2*i+1-(2*i+1+1-1-j) = j by omega, show 2*i+1+1-1-j = 2*i+1-j by omega, Bool.and_comm]]
  rw [show decide ((2*i+1+1)%2 = 1) = false from decide_eq_false (by omega), Bool.false_and]

theorem conv_shift (a : Nat → Bool) (h : a 0 = false) (m : Nat) : conv (fun t => a (t+1)) a m = conv a a (m+1) := by
  unfold conv
  rw [xorSum_succ_shift (m+1), h, Bool.false_and, Bool.false_xor]
  exact xorSum_congr _ _ _ fun j _ => by rw [show m+1-(j+1) = m-j by omega]

/-! ## The law -/

/-- The score of two neighboring columns, `b` on the right and `a` on the left, at index `i`. -/
def score (b a : Nat → Bool) (i : Nat) : Bool := xor (xor (a i) (b i)) (xor (conv a b (2*i)) (conv a b (2*i+1)))

/-- What a cell of Rule 30 or 210 adds to the score; `a t && b t` says that the cell and its right neighbor are both black. -/
def extra (b a : Nat → Bool) (i : Nat) : Bool :=
  xor (a i && b i) (xor (conv (fun t => a t && b t) a (2*i)) (conv (fun t => a t && b t) a (2*i+1)))

/-- The column left of `a`, if the cell of `a` has the rule with the two switches `r` and `q` and the column right of it is `b`.
`(r,q)` is `(0,0)` for Rule 90, `(1,0)` for Rule 150, `(1,1)` for Rule 30 and `(0,1)` for Rule 210. -/
def west (r q : Bool) (b a : Nat → Bool) (t : Nat) : Bool := xor (xor (a (t+1)) (r && a t)) (xor (b t) (q && (a t && b t)))

/-- **The change of the score from one pair of columns to the next**, for all four rules. For Rules 90 and 150 it is zero. -/
theorem change (r q : Bool) (b a : Nat → Bool) (h : a 0 = false) (i : Nat) :
    score a (west r q b a) i = xor (score b a i) (q && extra b a i) := by
  have e : ∀ m, conv (west r q b a) a m =
      xor (xor (conv a a (m+1)) (r && conv a a m)) (xor (conv a b m) (q && conv (fun t => a t && b t) a m)) := fun m => by
    unfold west
    rw [conv_xor (fun t => xor (a (t+1)) (r && a t)) (fun t => xor (b t) (q && (a t && b t))), conv_xor (fun t => a (t+1)),
      conv_xor b, conv_shift a h, conv_scale, conv_scale q fun t => a t && b t, conv_comm b a]
  unfold score extra
  rw [e, e, show 2*i+1+1 = 2*(i+1) by omega, conv_self_even, conv_self_even, conv_self_odd]
  unfold west
  generalize conv a b (2*i) = x1; generalize conv a b (2*i+1) = x2
  generalize conv (fun t => a t && b t) a (2*i) = x3; generalize conv (fun t => a t && b t) a (2*i+1) = x4
  cases a i <;> cases b i <;> cases a (i+1) <;> cases r <;> cases q <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl

/-- The cells left of a column `col 0` of any colors. Cell `s+1` (counted to the left) starts white and adds its left neighbor, its right neighbor and,
if `r s`, its own color: Rule 90 or Rule 150. -/
structure Half (r : Nat → Bool) (col : Nat → Nat → Bool) : Prop where
  start : ∀ s, col (s+1) 0 = false
  step : ∀ s t, col (s+1) (t+1) = xor (col (s+2) t) (xor (r s && col (s+1) t) (col s t))

theorem Half.west {r : Nat → Bool} {col : Nat → Nat → Bool} (h : Half r col) (s : Nat) :
    col (s+2) = west (r s) false (col s) (col (s+1)) := by
  funext t
  unfold Rule30ColumnLaw.west
  rw [h.step s t]
  cases col (s+2) t <;> cases r s <;> cases col (s+1) t <;> cases col s t <;> rfl

theorem Half.early {r : Nat → Bool} {col : Nat → Nat → Bool} (h : Half r col) : ∀ t s, t ≤ s → col (s+1) t = false
  | 0, s, _ => h.start s
  | t+1, s, hs => by
    obtain ⟨k, rfl⟩ : ∃ k, s = k+1 := ⟨s-1, by omega⟩
    rw [h.step, h.early t (k+2) (by omega), h.early t (k+1) (by omega), h.early t k (by omega)]; simp

/-- All pairs of neighboring columns have the same score. -/
theorem Half.same {r : Nat → Bool} {col : Nat → Nat → Bool} (h : Half r col) (i : Nat) :
    ∀ s, score (col s) (col (s+1)) i = score (col 0) (col 1) i
  | 0 => rfl
  | s+1 => by rw [h.west s, change _ _ _ _ (h.start s), h.same i s, Bool.false_and, Bool.xor_false]

/-- **The law.** Beside a left half of Rule 90 and Rule 150 cells in any arrangement that starts white, the score is zero. -/
theorem law {r : Nat → Bool} {col : Nat → Nat → Bool} (h : Half r col) (i : Nat) : score (col 0) (col 1) i = false := by
  rw [← h.same i (2*i+3)]
  have z : ∀ m, m ≤ 2*i+1 → conv (col (2*i+3+1)) (col (2*i+3)) m = false := fun m hm => by
    unfold conv
    rw [xorSum_congr _ _ (fun _ => false) fun j hj => by rw [h.early j (2*i+3) (by omega), Bool.false_and], xorSum_false]
  unfold score
  rw [z _ (by omega), z _ (by omega), h.early i (2*i+3) (by omega), h.early i (2*i+2) (by omega)]; rfl

/-! ## The converse -/

/-- `b` turns black first at tick `m`, and `a` one tick later. -/
structure Front (m : Nat) (b a : Nat → Bool) : Prop where
  right : ∀ t, t < m → b t = false
  black : b m = true
  left : ∀ t, t ≤ m → a t = false
  next : a (m+1) = true

theorem Front.step {m : Nat} {b a : Nat → Bool} (f : Front m b a) (h : ∀ i, score b a i = false) :
    Front (m+1) a (west (xor (a (m+2)) (b (m+1))) false b a) := by
  have low : ∀ t, t ≤ m+1 → west (xor (a (m+2)) (b (m+1))) false b a t = false := fun t ht => by
    unfold west
    by_cases h1 : t < m
    · rw [f.left (t+1) (by omega), f.left t (by omega), f.right t h1]; simp
    by_cases h2 : t = m
    · subst h2; rw [f.next, f.left t (by omega), f.black]; simp
    · obtain rfl : t = m+1 := by omega
      rw [f.next]; cases a (m+1+1) <;> cases b (m+1) <;> rfl
  refine ⟨fun t ht => f.left t (by omega), f.next, low, ?_⟩
  have s := change (xor (a (m+2)) (b (m+1))) false b a (f.left 0 (by omega)) (m+1)
  rw [h, Bool.false_and] at s
  generalize west (xor (a (m+2)) (b (m+1))) false b a = a' at low s ⊢
  have z : conv a' a (2*(m+1)) = false := by
    unfold conv
    rw [xorSum_congr _ _ (fun _ => false) fun j hj => ?_, xorSum_false]
    by_cases hj' : j ≤ m+1
    · rw [low j hj', Bool.false_and]
    · rw [f.left _ (by omega), Bool.and_false]
  have o : conv a' a (2*(m+1)+1) = a' (m+1+1) := by
    unfold conv
    rw [xorSum_single _ (m+2) _ (by omega) fun j hj ne => ?_, show 2*(m+1)+1-(m+2) = m+1 by omega, f.next, Bool.and_true]
    by_cases hj' : j ≤ m+1
    · rw [low j hj', Bool.false_and]
    · rw [f.left _ (by omega), Bool.and_false]
  unfold score at s
  rw [z, o, low _ (by omega), f.next] at s
  simpa using s

/-- The pairs of columns from right to left, and the switch each cell needs. -/
def pairs (m : Nat) (b a : Nat → Bool) : Nat → (Nat → Bool) × (Nat → Bool)
  | 0 => (b, a)
  | s+1 => let p := pairs m b a s; (p.2, west (xor (p.2 (m+s+2)) (p.1 (m+s+1))) false p.1 p.2)

def switch (m : Nat) (b a : Nat → Bool) (s : Nat) : Bool := xor ((pairs m b a s).2 (m+s+2)) ((pairs m b a s).1 (m+s+1))

theorem pairs_front {m : Nat} {b a : Nat → Bool} (f : Front m b a) (h : ∀ i, score b a i = false) :
    ∀ s, Front (m+s) (pairs m b a s).1 (pairs m b a s).2 ∧ ∀ i, score (pairs m b a s).1 (pairs m b a s).2 i = false
  | 0 => ⟨f, h⟩
  | s+1 => by
    obtain ⟨g, k⟩ := pairs_front f h s
    refine ⟨g.step k, fun i => ?_⟩
    show score (pairs m b a s).2 (west _ false (pairs m b a s).1 (pairs m b a s).2) i = false
    rw [change _ _ _ _ (g.left 0 (by omega)), k, Bool.false_and]; rfl

/-- **The converse.** If the score is zero at every index and the black edge moves left, some arrangement of Rules 90 and 150 makes the column `a` beside `b`. -/
theorem fits {m : Nat} {b a : Nat → Bool} (f : Front m b a) (h : ∀ i, score b a i = false) :
    ∃ r col, Half r col ∧ col 0 = b ∧ col 1 = a := by
  refine ⟨switch m b a, fun s => (pairs m b a s).1, ⟨fun s => ?_, fun s t => ?_⟩, rfl, rfl⟩
  · exact (pairs_front f h s).1.left 0 (by omega)
  · show (pairs m b a s).2 (t+1) = xor (west (switch m b a s) false (pairs m b a s).1 (pairs m b a s).2 t)
      (xor (switch m b a s && (pairs m b a s).2 t) ((pairs m b a s).1 t))
    unfold west
    generalize switch m b a s = k
    cases (pairs m b a s).2 (t+1) <;> cases (pairs m b a s).2 t <;> cases (pairs m b a s).1 t <;> cases k <;> rfl

/-- The black edge moves left by one cell per tick. -/
theorem Half.front {r : Nat → Bool} {col : Nat → Nat → Bool} (h : Half r col) {m : Nat} (w : ∀ t, t < m → col 0 t = false)
    (k : col 0 m = true) (s : Nat) : Front (m+s) (col s) (col (s+1)) := by
  have low : ∀ t s, t ≤ m+s → col (s+1) t = false := by
    intro t
    induction t with
    | zero => exact fun s _ => h.start s
    | succ t ih =>
      intro s hs
      rw [h.step, ih (s+1) (by omega), ih s (by omega)]
      cases s with
      | zero => rw [w t (by omega)]; simp
      | succ s => rw [ih s (by omega)]; simp
  have top : ∀ s, col s (m+s) = true := by
    intro s
    induction s with
    | zero => exact k
    | succ s ih => rw [← Nat.add_assoc, h.step, low _ (s+1) (by omega), low _ s (by omega), ih]; simp
  refine ⟨fun t ht => ?_, top s, fun t ht => low t s ht, top (s+1)⟩
  cases s with
  | zero => exact w t (by omega)
  | succ s => exact low t s (by omega)

/-- **The exact description.** Let `b` turn black first at tick `m`. A left half of Rule 90 and Rule 150 cells that starts white can show `a` beside `b` if and only if
`a` turns black first one tick later and the score of the two columns is zero at every index. -/
theorem beside {m : Nat} {b : Nat → Bool} (w : ∀ t, t < m → b t = false) (k : b m = true) (a : Nat → Bool) :
    (∃ r col, Half r col ∧ col 0 = b ∧ col 1 = a) ↔ Front m b a ∧ ∀ i, score b a i = false := by
  constructor
  · rintro ⟨r, col, h, rfl, rfl⟩
    exact ⟨h.front w k 0, law h⟩
  · exact fun ⟨f, h⟩ => fits f h

/-- Two different arrangements never show the same column beside `b`. -/
theorem unique {m : Nat} {r r' : Nat → Bool} {col col' : Nat → Nat → Bool} (h : Half r col) (h' : Half r' col')
    (w : ∀ t, t < m → col 0 t = false) (k : col 0 m = true) (e0 : col 0 = col' 0) (e1 : col 1 = col' 1) : r = r' ∧ col = col' := by
  have rule : ∀ s, col s = col' s → col (s+1) = col' (s+1) → r s = r' s := fun s p q => by
    have f := h.front w k s
    have g := h.front w k (s+1)
    have f' := h'.front (e0 ▸ w) (e0 ▸ k) (s+1)
    have a1 := g.left (m+s+1) (by omega)
    have a2 := f'.left (m+s+1) (by omega)
    rw [h.west s] at a1
    rw [h'.west s, ← p, ← q] at a2
    unfold Rule30ColumnLaw.west at a1 a2
    rw [f.next] at a1 a2
    generalize col (s+1) (m+s+1+1) = x at a1 a2
    generalize col s (m+s+1) = y at a1 a2
    revert a1 a2
    cases r s <;> cases r' s <;> cases x <;> cases y <;> decide
  have all : ∀ s, col s = col' s ∧ col (s+1) = col' (s+1) := by
    intro s
    induction s with
    | zero => exact ⟨e0, e1⟩
    | succ s ih => exact ⟨ih.2, by rw [h.west s, h'.west s, rule s ih.1 ih.2, ih.1, ih.2]⟩
  exact ⟨funext fun s => rule s (all s).1 (all s).2, funext fun s => (all s).1⟩

/-! ## Rule 30 at the center, one black cell, any right half -/

/-- The color of the cell right of the center at the white ticks of the center. Only these ticks matter for the center. -/
def seen (c d : Nat → Bool) (t : Nat) : Bool := !c t && d t

/-- **The law at the center.** The center follows Rule 30 and starts black, the cells left of it start white and follow Rule 90 or Rule 150 in any arrangement.
`d` is the column right of the center, with any colors. For a given center this condition is linear in the colors seen. -/
theorem center_law {r : Nat → Bool} {col : Nat → Nat → Bool} (h : Half r col) (d : Nat → Bool) (c0 : col 0 0 = true)
    (hc : ∀ t, col 0 (t+1) = xor (col 1 t) (col 0 t || d t)) (i : Nat) :
    xor (xor (seen (col 0) d i) (col 0 i)) (xor (col 0 (2*i+1)) (col 0 (2*i+2))) =
      xor (conv (seen (col 0) d) (col 0) (2*i)) (conv (seen (col 0) d) (col 0) (2*i+1)) := by
  have l := law h i
  generalize col 0 = c at *
  have ha : col 1 = fun t => xor (xor (c (t+1)) (c t)) (seen c d t) := by
    funext t; rw [hc]; unfold seen; cases col 1 t <;> cases c t <;> cases d t <;> rfl
  have sh : ∀ m, conv (fun t => c (t+1)) c m = xor (conv c c (m+1)) (c (m+1)) := fun m => by
    unfold conv
    rw [xorSum_succ_shift (m+1), c0, Bool.true_and, xorSum_congr _ (fun j => c (j+1) && c (m-j)) (fun j => c (j+1) && c (m+1-(j+1)))
      fun j _ => by rw [show m+1-(j+1) = m-j by omega]]
    show _ = xor (xor (c (m+1)) _) (c (m+1))
    cases c (m+1) <;> simp
  have e : ∀ m, conv (col 1) c m = xor (xor (xor (conv c c (m+1)) (c (m+1))) (conv c c m)) (conv (seen c d) c m) := fun m => by
    rw [ha, conv_xor (fun t => xor (c (t+1)) (c t)), conv_xor (fun t => c (t+1)), sh]
  unfold score at l
  rw [e, e, show 2*i+1+1 = 2*(i+1) by omega, conv_self_even, conv_self_even, conv_self_odd, ha] at l
  rw [show 2*i+2 = 2*(i+1) by omega]
  dsimp only at l
  revert l
  generalize conv (seen c d) c (2*i) = x1; generalize conv (seen c d) c (2*i+1) = x2
  generalize seen c d i = x3; generalize c (2*i+1) = x4; generalize c (2*(i+1)) = x5
  cases c i <;> cases c (i+1) <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> decide

/-- An example of its use: such a center does not stay black, whatever the arrangement on the left and the colors on the right. -/
theorem not_black {r : Nat → Bool} {col : Nat → Nat → Bool} (h : Half r col) (d : Nat → Bool) (c0 : col 0 0 = true)
    (hc : ∀ t, col 0 (t+1) = xor (col 1 t) (col 0 t || d t)) (T : Nat) : ∃ t, T ≤ t ∧ col 0 t = false := by
  refine Classical.byContradiction fun no => ?_
  have on : ∀ t, T ≤ t → col 0 t = true := fun t ht => by
    cases e : col 0 t with
    | true => rfl
    | false => exact absurd ⟨t, ht, e⟩ no
  have cut : ∀ n, xorSum (T+n) (fun j => seen (col 0) d j && true) = xorSum T (fun j => seen (col 0) d j && true) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have z : seen (col 0) d (T+n) = false := by unfold seen; rw [on (T+n) (by omega)]; rfl
      show xor (xorSum (T+n) fun j => seen (col 0) d j && true) (seen (col 0) d (T+n) && true) = _
      rw [ih, z]; simp
  have s : ∀ m, 2*T ≤ m → conv (seen (col 0) d) (col 0) m = xorSum T (fun j => seen (col 0) d j && true) := fun m hm => by
    rw [← cut (m+1-T), show T+(m+1-T) = m+1 by omega]
    refine xorSum_congr _ _ _ fun j hj => ?_
    by_cases q : T ≤ j
    · unfold seen; rw [on j q]; rfl
    · rw [on (m-j) (by omega)]
  have l := center_law h d c0 hc T
  rw [s _ (by omega), s _ (by omega), on T (by omega), on (2*T+1) (by omega), on (2*T+2) (by omega)] at l
  unfold seen at l
  rw [on T (by omega)] at l
  revert l; cases xorSum T (fun j => (!col 0 j && d j) && true) <;> simp

/-! ## The white ticks of such a center -/

/-- A world of this kind, seen from its center: one black cell at the start, Rule 30 at the center, Rule 90 or Rule 150 at every cell left of it in any arrangement, and a
right neighbor `d` with any colors. -/
structure Center (r : Nat → Bool) (col : Nat → Nat → Bool) (d : Nat → Bool) : Prop where
  half : Half r col
  black : col 0 0 = true
  step : ∀ t, col 0 (t+1) = xor (col 1 t) (col 0 t || d t)

/-- The colors of such a world, row by row, for any arrangement `r` and any colors `d` on the right. -/
def world (r d : Nat → Bool) : Nat → Nat → Bool
  | 0, s => decide (s = 0)
  | t+1, 0 => xor (world r d t 1) (world r d t 0 || d t)
  | t+1, s+1 => xor (world r d t (s+2)) (xor (r s && world r d t (s+1)) (world r d t s))

/-- There is such a world for every arrangement and all colors on the right. -/
theorem world_center (r d : Nat → Bool) : Center r (fun s t => world r d t s) d :=
  ⟨⟨fun s => by simp [world], fun _ _ => rfl⟩, rfl, fun _ => rfl⟩

/-- The law in terms of the white ticks. -/
theorem white_law {r : Nat → Bool} {col : Nat → Nat → Bool} {d : Nat → Bool} (h : Center r col d) (i : Nat) :
    xor (xor (seen (col 0) d i) (seen (col 0) d (2*i+1))) (xor (col 0 i) (xor (col 0 (2*i+1)) (col 0 (2*i+2)))) =
      xor (conv (seen (col 0) d) (fun t => !col 0 t) (2*i)) (conv (seen (col 0) d) (fun t => !col 0 t) (2*i+1)) := by
  have l := center_law h.half d h.black h.step i
  have e : ∀ m, conv (seen (col 0) d) (col 0) m = xor (xorSum (m+1) (seen (col 0) d)) (conv (seen (col 0) d) (fun t => !col 0 t) m) := fun m => by
    unfold conv
    rw [← xorSum_xor]
    exact xorSum_congr _ _ _ fun j _ => by dsimp only; cases seen (col 0) d j <;> cases col 0 (m-j) <;> rfl
  rw [e, e] at l
  have s : xorSum (2*i+1+1) (seen (col 0) d) = xor (xorSum (2*i+1) (seen (col 0) d)) (seen (col 0) d (2*i+1)) := rfl
  rw [s] at l
  revert l
  generalize xorSum (2*i+1) (seen (col 0) d) = x1
  generalize conv (seen (col 0) d) (fun t => !col 0 t) (2*i) = x2; generalize conv (seen (col 0) d) (fun t => !col 0 t) (2*i+1) = x3
  generalize seen (col 0) d (2*i+1) = x4; generalize seen (col 0) d i = x5
  cases col 0 i <;> cases col 0 (2*i+1) <;> cases col 0 (2*i+2) <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> decide

/-- **Sums of two white ticks.** For every `i`, one of the ticks `i`, `2 i + 1`, `2 i + 2` is white, or `2 i` or `2 i + 1` is the sum of two white ticks. -/
theorem sum_of_two {r : Nat → Bool} {col : Nat → Nat → Bool} {d : Nat → Bool} (h : Center r col d) (i : Nat) :
    (col 0 i = false ∨ col 0 (2*i+1) = false ∨ col 0 (2*i+2) = false) ∨
      ∃ j k, col 0 j = false ∧ col 0 k = false ∧ (j+k = 2*i ∨ j+k = 2*i+1) := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨n1, n2⟩ := not_or.1 no
  have a : col 0 i = true := by cases e : col 0 i with | true => rfl | false => exact absurd (.inl e) n1
  have b : col 0 (2*i+1) = true := by cases e : col 0 (2*i+1) with | true => rfl | false => exact absurd (.inr (.inl e)) n1
  have c : col 0 (2*i+2) = true := by cases e : col 0 (2*i+2) with | true => rfl | false => exact absurd (.inr (.inr e)) n1
  have z : ∀ m, m = 2*i ∨ m = 2*i+1 → conv (seen (col 0) d) (fun t => !col 0 t) m = false := fun m hm => by
    unfold conv
    rw [xorSum_congr _ _ (fun _ => false) fun j hj => ?_, xorSum_false]
    unfold seen
    cases e : col 0 j with
    | true => rfl
    | false =>
      cases f : col 0 (m-j) with
      | true => simp [f]
      | false => exact absurd ⟨j, m-j, e, f, by omega⟩ n2
  have l := white_law h i
  rw [z _ (.inl rfl), z _ (.inr rfl), a, b, c] at l
  unfold seen at l
  rw [a, b] at l
  revert l; simp

/-! ### Counting -/

/-- the sums of two entries of a list -/
def sums : List Nat → List Nat
  | [] => []
  | a :: l => (a :: l).map (a + ·) ++ sums l

theorem sums_length : ∀ l : List Nat, 2 * (sums l).length = l.length * (l.length + 1)
  | [] => rfl
  | a :: l => by
    have := sums_length l
    simp only [sums, List.length_append, List.length_map, List.length_cons, Nat.mul_add, Nat.add_mul] at this ⊢; omega

theorem mem_sums : ∀ {l : List Nat} {j k : Nat}, j ∈ l → k ∈ l → j + k ∈ sums l
  | a :: l, j, k, hj, hk => by
    rw [sums, List.mem_append]
    rcases List.mem_cons.1 hj with rfl | hj'
    · exact .inl (List.mem_map.2 ⟨k, hk, rfl⟩)
    · rcases List.mem_cons.1 hk with rfl | hk'
      · exact .inl (List.mem_map.2 ⟨j, hj, Nat.add_comm _ _⟩)
      · exact .inr (mem_sums hj' hk')

/-- the white ticks before `n` -/
def whites (c : Nat → Bool) (n : Nat) : List Nat := (List.range n).filter fun t => !c t

theorem mem_whites {c : Nat → Bool} {n t : Nat} : t ∈ whites c n ↔ t < n ∧ c t = false := by simp [whites]

/-- **A lower bound for the white ticks.** If `m` of the ticks `0, …, 2 n` are white, then `2 n ≤ m (m + 5)`. So up to tick `T` there are at least about `√T` white ticks. -/
theorem white_count {r : Nat → Bool} {col : Nat → Nat → Bool} {d : Nat → Bool} (h : Center r col d) (n : Nat) :
    2 * n ≤ (whites (col 0) (2*n+1)).length * ((whites (col 0) (2*n+1)).length + 5) := by
  have key := List.Nodup.length_le_of_subset (l₁ := List.range n) (l₂ := whites (col 0) (2*n+1) ++ ((whites (col 0) (2*n+1)).map (fun t => (t-1)/2) ++ (sums (whites (col 0) (2*n+1))).map (· / 2)))
    List.nodup_range fun i hi => by
      have hi := List.mem_range.1 hi
      simp only [List.mem_append, List.mem_map]
      rcases sum_of_two h i with (e | e | e) | ⟨j, k, ej, ek, s⟩
      · exact .inl (mem_whites.2 ⟨by omega, e⟩)
      · exact .inr (.inl ⟨_, mem_whites.2 ⟨by omega, e⟩, by omega⟩)
      · exact .inr (.inl ⟨_, mem_whites.2 ⟨by omega, e⟩, by omega⟩)
      · exact .inr (.inr ⟨j+k, mem_sums (mem_whites.2 ⟨by omega, ej⟩) (mem_whites.2 ⟨by omega, ek⟩), by omega⟩)
  have l := sums_length (whites (col 0) (2*n+1))
  simp only [List.length_range, List.length_append, List.length_map] at key
  rw [Nat.mul_add] at l ⊢; omega

/-! ### Repeating centers -/

/-- the two numbers in `B, …, B + 2 P - 1` with the same remainder as `q` -/
def twice (B P q : Nat) : List Nat := [B + (q + B*(P-1)) % P, B + (q + B*(P-1)) % P + P]

theorem mem_twice {B P q t : Nat} (hP : 0 < P) (e : t % P = q % P) (h : B ≤ t) (h' : t < B + 2*P) : t ∈ twice B P q := by
  obtain ⟨x, rfl⟩ : ∃ x, t = B + x := ⟨t-B, by omega⟩
  have m : (q + B*(P-1)) % P = x % P := by
    rw [Nat.add_mod, ← e, ← Nat.add_mod, show B + x + B*(P-1) = x + P*B by
      obtain ⟨k, rfl⟩ : ∃ k, P = k+1 := ⟨P-1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega, Nat.add_mul_mod_self_left]
  simp only [twice, m, List.mem_cons, List.not_mem_nil, or_false]
  by_cases c : x < P
  · left; rw [Nat.mod_eq_of_lt c]
  · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem twice_length (B P : Nat) (f : Nat → Nat) : ∀ l : List Nat, (l.flatMap fun q => (twice B P q).map f).length = 2 * l.length
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.length_append, twice_length B P f l, List.length_cons]; simp [twice]; omega

/-- the white ticks of the first period, which starts at tick `S` -/
def cycle (c : Nat → Bool) (S P : Nat) : List Nat := ((List.range P).filter fun t => !c (S+t)).map (S + ·)

theorem mem_cycle {c : Nat → Bool} {S P t : Nat} (h : S ≤ t) (h' : t < S+P) (e : c t = false) : t ∈ cycle c S P :=
  List.mem_map.2 ⟨t-S, List.mem_filter.2 ⟨List.mem_range.2 (by omega), by rw [show S+(t-S) = t by omega, e]; rfl⟩, by omega⟩

/-- a white tick of the repeating part has a copy in the first period -/
theorem copy {c : Nat → Bool} {S P : Nat} (hP : 0 < P) (per : ∀ t, S ≤ t → c (t+P) = c t) : ∀ t, S ≤ t → c t = false →
    ∃ q, q ∈ cycle c S P ∧ q % P = t % P := fun t => by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro h e
    by_cases c : t < S+P
    · exact ⟨t, mem_cycle h c e, rfl⟩
    · obtain ⟨q, hq, m⟩ := ih (t-P) (by omega) (by omega) (by rw [← per (t-P) (by omega), show t-P+P = t by omega]; exact e)
      exact ⟨q, hq, by rw [m, Nat.mod_eq_sub_mod (show t ≥ P by omega)]⟩

private theorem mod_add {a b a' b' P : Nat} (h : a % P = a' % P) (h' : b % P = b' % P) : (a+b) % P = (a'+b') % P := by
  rw [Nat.add_mod, h, h', ← Nat.add_mod]

/-- **A repeating center needs many white ticks or a late start.** If the center repeats with period `P` from tick `S` on, with `r` white ticks per period and `s` white ticks
before `S`, then `P ≤ r (r + 2 s + 4)`. This holds for every arrangement of Rules 90 and 150 on the left and all colors on the right. -/
theorem repeating {r : Nat → Bool} {col : Nat → Nat → Bool} {d : Nat → Bool} (h : Center r col d) {S P : Nat} (hP : 0 < P)
    (per : ∀ t, S ≤ t → col 0 (t+P) = col 0 t) :
    P ≤ (cycle (col 0) S P).length * ((cycle (col 0) S P).length + 2 * (whites (col 0) S).length + 4) := by
  have key := List.Nodup.length_le_of_subset (l₁ := (List.range P).map (S + ·))
    (l₂ := cycle (col 0) S P ++ (((cycle (col 0) S P).flatMap fun q => (twice (2*S+1) P q).map fun t => (t-1)/2) ++
      ((sums (cycle (col 0) S P) ++ (cycle (col 0) S P).flatMap fun q => (whites (col 0) S).map (q + ·)).flatMap fun q => (twice (2*S) P q).map (· / 2))))
    (by rw [List.nodup_iff_pairwise_ne, List.pairwise_map]; exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun n e => n (by omega)) fun i hi => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
      have hy := List.mem_range.1 hy
      simp only [List.mem_append, List.mem_flatMap]
      have near : ∀ t, t = 2*(S+y)+1 ∨ t = 2*(S+y)+2 → col 0 t = false →
          ∃ q, q ∈ cycle (col 0) S P ∧ S+y ∈ (twice (2*S+1) P q).map fun t => (t-1)/2 := fun t ht e => by
        obtain ⟨q, hq, m⟩ := copy hP per t (by omega) e
        exact ⟨q, hq, List.mem_map.2 ⟨t, mem_twice hP m.symm (by omega) (by omega), by omega⟩⟩
      rcases sum_of_two h (S+y) with (e | e | e) | ⟨j, k, ej, ek, s⟩
      · exact .inl (mem_cycle (by omega) (by omega) e)
      · exact .inr (.inl (near _ (.inl rfl) e))
      · exact .inr (.inl (near _ (.inr rfl) e))
      · refine .inr (.inr ?_)
        have fin : ∀ q, q % P = (j+k) % P → S+y ∈ (twice (2*S) P q).map (· / 2) := fun q m =>
          List.mem_map.2 ⟨j+k, mem_twice hP m.symm (by omega) (by omega), by omega⟩
        by_cases hj : S ≤ j
        · obtain ⟨q, hq, m⟩ := copy hP per j hj ej
          by_cases hk : S ≤ k
          · obtain ⟨q', hq', m'⟩ := copy hP per k hk ek
            exact ⟨q+q', .inl (mem_sums hq hq'), fin _ (mod_add m m')⟩
          · exact ⟨q+k, .inr ⟨q, hq, List.mem_map.2 ⟨k, mem_whites.2 ⟨by omega, ek⟩, rfl⟩⟩, fin _ (mod_add m rfl)⟩
        · obtain ⟨q, hq, m⟩ := copy hP per k (by omega) ek
          exact ⟨q+j, .inr ⟨q, hq, List.mem_map.2 ⟨j, mem_whites.2 ⟨by omega, ej⟩, rfl⟩⟩, fin _ (by rw [Nat.add_comm j k]; exact mod_add m rfl)⟩
  have l := sums_length (cycle (col 0) S P)
  have cross : ∀ a b : List Nat, (a.flatMap fun q => b.map (q + ·)).length = a.length * b.length := fun a b => by
    induction a with
    | nil => simp
    | cons x a ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.add_mul]; omega
  simp only [List.length_map, List.length_range, List.length_append, twice_length, cross] at key
  generalize (cycle (col 0) S P).length = x at *
  generalize (whites (col 0) S).length = z at *
  have e1 : x * (x + 2*z + 4) = x*(x+1) + 2*(x*z) + 3*x := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm]; omega
  omega

/-! ## Rule 30 itself -/

/-- For Rule 30 the left neighbor column is `west true true`. -/
theorem west_rule30 (a b l : Nat → Bool) (h : ∀ t, a (t+1) = xor (l t) (a t || b t)) : l = west true true b a := by
  funext t; unfold west; rw [h]; cases l t <;> cases a t <;> cases b t <;> rfl

/-- **Rule 30 changes the score from column to column by exactly `extra`**, in any world and at any cell that starts white. -/
theorem rule30 (a b l : Nat → Bool) (h0 : a 0 = false) (h : ∀ t, a (t+1) = xor (l t) (a t || b t)) (i : Nat) :
    score a l i = xor (score b a i) (extra b a i) := by
  rw [west_rule30 a b l h, change _ _ _ _ h0, Bool.true_and]

end Ruliology.CellularAutomata.Rule30ColumnLaw
