/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.Diameter

/-!
# Bounds on hitting times and on the diameter

Let $M$ be a finite Markov decision process with transition probabilities $p(y \mid x, a)$, let
$\pi$ be a stationary deterministic policy and let $s'$ be a state. A function $w \ge 0$ on the
states with
$$
w(x) \ge 1 + \sum_{y \ne s'} p(y \mid x, \pi(x))\, w(y) \quad \text{for every state } x
$$
bounds the expected hitting time of $s'$ from every state $s$:
$\mathbb E[T(s' \mid M, \pi, s)] \le w(s)$.

* `MDP.expectedHittingTime_le_of_supersolution`: this bound.
* `MDP.diameter_le_of_supersolution`: if every ordered pair of distinct states $(s, s')$ has such a
  policy and such a function with $w(s) \le D$, the diameter is at most $D$.
* `exists_policy_dist`: in a graph where every vertex reaches a target $j$ along at most $L$ edges,
  some choice of one edge at each vertex decreases a distance $d \le L$ to $j$ by at least $1$ at
  every vertex other than $j$.
* `MDP.diameter_le_of_paths`: a deterministic process in which every state reaches every state in
  at most $L$ steps has diameter at most $L$.
* `shiftMove` and `exists_shiftMove_word`: on the states $0, \dots, m - 1$, the action
  $b \in \{0, \dots, B - 1\}$ moves from $i$ to $(B i + b) \bmod m$; when $m \le B^L$, every state
  reaches every state by a word of exactly $L$ moves.

## Proof

The probability $P(T > t)$ is the row sum at $s$ of the $t$-th power of the transition matrix with
the transitions into $s'$ removed; the partial sums of these row sums are at most $w(s)$, by
induction on the number of terms. For the shift moves, $L$ moves with the digits of $v < B^L$ in
base $B$ lead from $i$ to $(B^L i + v) \bmod m$, and a suitable $v < m$ gives every target.

## References

* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal
  of Machine Learning Research 11 (2010), 1563–1600, Definition 1 and Section 6.
-/

@[expose] public section

open Finset Filter
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

namespace MDP

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

/-! ### Hitting times bounded by supersolutions -/

omit [Fintype A] in
-- the partial sums of the row sums of the powers of the transition matrix of `π` with the
-- transitions into `s'` removed are at most a supersolution
private theorem sum_range_rowSum_pow_le (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (s' : S)
    {w : S → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : ∀ x, 1 + ∑ y ∈ univ.erase s', M.prob x (π x) y * w y ≤ w x) :
    ∀ N x, ∑ t ∈ range N, ∑ y, (transitionMatrix (M.stopAt s') π ^ t) x y ≤ w x := by
  set Q := transitionMatrix (M.stopAt s') π with hQ
  have hQx : ∀ x y, Q x y = if y = s' then 0 else M.prob x (π x) y := by
    intro x y
    simp [hQ, transitionMatrix, stopAt]
  have hQ0 : ∀ x y, 0 ≤ Q x y := by
    intro x y
    rw [hQx]
    split_ifs
    · exact le_rfl
    · exact hM.1 _ _ _
  have hQw : ∀ x, ∑ z, Q x z * w z = ∑ y ∈ univ.erase s', M.prob x (π x) y * w y := by
    intro x
    rw [← Finset.sum_erase_add _ _ (mem_univ s'), hQx x s']
    simp only [↓reduceIte, zero_mul, add_zero]
    refine sum_congr rfl fun y hy ↦ ?_
    rw [hQx]
    simp [ne_of_mem_erase hy]
  intro N
  induction N with
  | zero => intro x; simpa using hw0 x
  | succ N ih =>
    intro x
    rw [sum_range_succ']
    have h1 : ∑ t ∈ range N, ∑ y, (Q ^ (t + 1)) x y =
        ∑ z, Q x z * ∑ t ∈ range N, ∑ y, (Q ^ t) z y := by
      simp only [pow_succ', Matrix.mul_apply]
      calc ∑ t ∈ range N, ∑ y, ∑ z, Q x z * (Q ^ t) z y
          = ∑ t ∈ range N, ∑ z, Q x z * ∑ y, (Q ^ t) z y := by
            refine sum_congr rfl fun t _ ↦ ?_
            rw [sum_comm]
            simp only [mul_sum]
        _ = ∑ z, Q x z * ∑ t ∈ range N, ∑ y, (Q ^ t) z y := by
            rw [sum_comm]
            simp only [mul_sum]
    have h2 : ∑ y, (Q ^ 0) x y = 1 := by
      simp [Matrix.one_apply]
    rw [h1, h2]
    calc ∑ z, Q x z * ∑ t ∈ range N, ∑ y, (Q ^ t) z y + 1 ≤ ∑ z, Q x z * w z + 1 := by
          gcongr with z
          · exact hQ0 x z
          · exact ih z
      _ ≤ w x := by rw [hQw]; linarith [hw x]

/-- **Hitting times bounded by a supersolution. For a Markov decision process with a finite set of
states, a finite set of actions and transition probabilities $p(y \mid x, a)$ that are nonnegative
and sum to $1$ over $y$, a stationary deterministic policy $\pi$, states $s$ and $s'$, and a
function $w \ge 0$ on the states with $w(x) \ge 1 + \sum_{y \ne s'} p(y \mid x, \pi(x)) w(y)$ for
every state $x$: the expected hitting time of $s'$ when $\pi$ is run from $s$ is at most $w(s)$.**

Source: derived here. -/
theorem expectedHittingTime_le_of_supersolution (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A)
    (s s' : S) {w : S → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : ∀ x, 1 + ∑ y ∈ univ.erase s', M.prob x (π x) y * w y ≤ w x) :
    expectedHittingTime M hM π s s' ≤ ENNReal.ofReal (w s) := by
  have hpow := transitionMatrix_pow_nonneg_and_sum_le (stopAt_substochastic M hM s') π
  have hnn : ∀ t, 0 ≤ ∑ y, (transitionMatrix (M.stopAt s') π ^ t) s y :=
    fun t ↦ sum_nonneg fun y _ ↦ (hpow t).1 s y
  rw [expectedHittingTime]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  simp only [hittingTimeTail_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hnn t]
  exact ENNReal.ofReal_le_ofReal (sum_range_rowSum_pow_le M hM π s' hw0 hw N s)

/-- **The diameter bounded by supersolutions. For a Markov decision process with a finite set of
states, a finite set of actions and transition probabilities $p(y \mid x, a)$ that are nonnegative
and sum to $1$ over $y$, and a real number $D$ such that every ordered pair of distinct states
$(s, s')$ has a stationary deterministic policy $\pi$ and a function $w \ge 0$ on the states with
$w(x) \ge 1 + \sum_{y \ne s'} p(y \mid x, \pi(x)) w(y)$ for every state $x$ and $w(s) \le D$: the
diameter is at most $D$.**

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Definition 1, which defines the diameter;
derived here. -/
theorem diameter_le_of_supersolution (M : MDP S A ℝ) (hM : M.Stochastic) {D : ℝ}
    (h : ∀ s s', s ≠ s' → ∃ π : S → A, ∃ w : S → ℝ, (∀ x, 0 ≤ w x) ∧
      (∀ x, 1 + ∑ y ∈ univ.erase s', M.prob x (π x) y * w y ≤ w x) ∧ w s ≤ D) :
    diameter M hM ≤ ENNReal.ofReal D := by
  refine iSup_le fun s ↦ iSup_le fun s' ↦ iSup_le fun hss' ↦ ?_
  obtain ⟨π, w, hw0, hw, hws⟩ := h s s' hss'
  exact (iInf_le _ π).trans ((expectedHittingTime_le_of_supersolution M hM π s s' hw0 hw).trans
    (ENNReal.ofReal_le_ofReal hws))

end MDP

/-! ### Shortest paths in a deterministic graph -/

section Paths

variable {X B : Type*}

/-- **Shortest paths in a deterministic graph. For a map $\mathrm{next}(x, b)$ of the vertices $x$
and a nonempty set of labels $b$, a target vertex $j$ and a natural number $L$ such that from every
vertex some word of at most $L$ labels leads to $j$: there are a label $\pi(x)$ at each vertex and a
function $d \le L$ with $d(j) = 0$ and $d(\mathrm{next}(x, \pi(x))) + 1 \le d(x)$ for every vertex
$x \ne j$.**

Source: derived here; $d$ is the length of a shortest word leading to $j$. -/
theorem exists_policy_dist [Nonempty B] (next : X → B → X) (j : X) {L : ℕ}
    (h : ∀ x, ∃ w : List B, w.length ≤ L ∧ w.foldl next x = j) :
    ∃ π : X → B, ∃ d : X → ℕ, d j = 0 ∧ (∀ x, d x ≤ L) ∧
      ∀ x, x ≠ j → d (next x (π x)) + 1 ≤ d x := by
  classical
  have hex : ∀ x, ∃ n, ∃ w : List B, w.length = n ∧ w.foldl next x = j := fun x ↦ by
    obtain ⟨w, -, hw⟩ := h x
    exact ⟨w.length, w, rfl, hw⟩
  set d : X → ℕ := fun x ↦ Nat.find (hex x) with hd
  have hdle : ∀ x {w : List B}, w.foldl next x = j → d x ≤ w.length := fun x w hw ↦
    Nat.find_min' (hex x) ⟨w, rfl, hw⟩
  have hstep : ∀ x, x ≠ j → ∃ b, d (next x b) + 1 ≤ d x := by
    intro x hx
    obtain ⟨w, hwl, hw⟩ := Nat.find_spec (hex x)
    cases w with
    | nil => exact absurd hw hx
    | cons b w =>
      refine ⟨b, ?_⟩
      have := hdle (next x b) (w := w) hw
      simp only [List.length_cons] at hwl
      change d (next x b) + 1 ≤ Nat.find (hex x)
      omega
  refine ⟨fun x ↦ if hx : x ≠ j then (hstep x hx).choose else Classical.arbitrary B, d, ?_, ?_, ?_⟩
  · exact le_antisymm (hdle j (w := []) rfl) (Nat.zero_le _)
  · intro x
    obtain ⟨w, hwl, hw⟩ := h x
    exact (hdle x hw).trans hwl
  · intro x hx
    simp only [hx, ne_eq, not_false_eq_true, dite_true]
    exact (hstep x hx).choose_spec

end Paths

/-! ### Deterministic transitions -/

namespace MDP

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

/-- **Deterministic processes. For a Markov decision process with a finite set of states and a
nonempty finite set of actions whose action $a$ moves from $x$ to $\mathrm{next}(x, a)$ with
probability $1$, and a natural number $L$ such that every state reaches every state along a word of
at most $L$ actions: the diameter is at most $L$.**

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Definition 1, which defines the diameter;
derived here. -/
theorem diameter_le_of_paths [Nonempty A] (M : MDP S A ℝ) (hM : M.Stochastic) (next : S → A → S)
    (hdet : ∀ x a y, M.prob x a y = if y = next x a then 1 else 0) {L : ℕ}
    (hpath : ∀ x y, ∃ w : List A, w.length ≤ L ∧ w.foldl next x = y) :
    diameter M hM ≤ L := by
  have hD := diameter_le_of_supersolution M hM (D := L) fun s s' _ ↦ by
    obtain ⟨π, d, hd0, hdL, hd⟩ := exists_policy_dist next s' (fun x ↦ hpath x s')
    refine ⟨π, fun x ↦ if x = s' then (L : ℝ) + 1 else d x, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
    · dsimp only
      split_ifs <;> positivity
    · have hsum : ∑ y ∈ univ.erase s', M.prob x (π x) y *
          (if y = s' then (L : ℝ) + 1 else d y) =
          if next x (π x) = s' then 0 else (d (next x (π x)) : ℝ) := by
        simp only [hdet, ite_mul, one_mul, zero_mul]
        rw [sum_ite_eq' (univ.erase s') (next x (π x))]
        by_cases hn : next x (π x) = s'
        · simp [hn]
        · simp [hn]
      rw [hsum]
      by_cases hx : x = s'
      · subst hx
        simp only [↓reduceIte]
        split_ifs
        · linarith
        · have := hdL (next x (π x))
          have : ((d (next x (π x)) : ℕ) : ℝ) ≤ L := by exact_mod_cast this
          linarith
      · simp only [hx, ↓reduceIte]
        have h1 := hd x hx
        split_ifs with hn
        · have : 1 ≤ d x := by omega
          have : (1 : ℝ) ≤ d x := by exact_mod_cast this
          linarith
        · have : ((d (next x (π x)) + 1 : ℕ) : ℝ) ≤ d x := by exact_mod_cast h1
          push_cast at this
          linarith
    · simp only [‹s ≠ s'›, ↓reduceIte]
      exact_mod_cast hdL s
  simpa using hD

end MDP

/-! ### The shift graph -/

section Shift

/-- **Shift moves: for natural numbers $B$ and $m \ge 1$, the action $b \in \{0, \dots, B - 1\}$
moves the state $i \in \{0, \dots, m - 1\}$ to $(B i + b) \bmod m$.**

Source: introduced here. In the lower bound of T. Jaksch, R. Ortner and P. Auer, *Near-optimal
regret bounds for reinforcement learning*, Journal of Machine Learning Research 11 (2010),
1563–1600, Section 6, a tree of actions joins copies of a two-state process; these moves can take
its place. -/
def shiftMove (B : ℕ) {m : ℕ} [NeZero m] (i : Fin m) (b : Fin B) : Fin m :=
  ⟨(B * i + b) % m, Nat.mod_lt _ (NeZero.pos m)⟩

-- every target `(B ^ L * i + v) mod m` with `v < B ^ L` is reached from `i` in `L` shifts
private theorem exists_word_val (B : ℕ) {m : ℕ} [NeZero m] (i : Fin m) :
    ∀ L v, v < B ^ L → ∃ w : List (Fin B), w.length = L ∧
      ((w.foldl (shiftMove B) i : Fin m) : ℕ) = (B ^ L * i + v) % m
  | 0, v, hv => by
    refine ⟨[], rfl, ?_⟩
    have : v = 0 := by simpa using hv
    subst this
    simp [Nat.mod_eq_of_lt i.isLt]
  | L + 1, v, hv => by
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · subst h
        simp at hv
      · exact h
    obtain ⟨w, hwl, hw⟩ := exists_word_val B i L (v / B) (by
      rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
      exact hv)
    refine ⟨w ++ [⟨v % B, Nat.mod_lt _ hB⟩], by simp [hwl], ?_⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (B * ((w.foldl (shiftMove B) i : Fin m) : ℕ) + v % B) % m = _
    rw [hw]
    conv_rhs => rw [← Nat.div_add_mod v B]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1
    ring

/-- **Every state is reached in $L$ shift moves. For natural numbers $B$, $m \ge 1$ and $L$ with
$m \le B^L$, and states $i$ and $j$ in $\{0, \dots, m - 1\}$: some word of $L$ shift moves
leads from $i$ to $j$.**

Source: derived here, with the digits in base $B$. -/
theorem exists_shiftMove_word (B : ℕ) {m : ℕ} [NeZero m] {L : ℕ} (hL : m ≤ B ^ L) (i j : Fin m) :
    ∃ w : List (Fin B), w.length = L ∧ w.foldl (shiftMove B) i = j := by
  set a := (B ^ L * i) % m with ha
  have ham : a < m := Nat.mod_lt _ (NeZero.pos m)
  obtain ⟨w, hwl, hw⟩ := exists_word_val B i L ((j + (m - a)) % m)
    ((Nat.mod_lt _ (NeZero.pos m)).trans_le hL)
  refine ⟨w, hwl, Fin.ext ?_⟩
  have : a + (j + (m - a)) = j + m := by omega
  rw [hw, Nat.add_mod_mod, Nat.add_mod, ← ha, Nat.add_mod_mod, this, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

end Shift

end Cslib.Algorithms.Lean.MarkovDecision
