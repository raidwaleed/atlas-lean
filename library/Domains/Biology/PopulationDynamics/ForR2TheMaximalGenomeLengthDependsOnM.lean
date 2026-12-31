/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# For the altruistic replicase `R₂`, the maximal genome length depends on `M`

We work in the mutation–selection–cell-division model of Bianconi, Zhao, Chen and Nowak.
Protocells hold `i` replicases `A` and `j` inactive sequences `B`. Every sequence replicates on
its own. An `A` copies to an `A` with probability `Q = (1 - μ) ^ L` and to a `B` otherwise.
There is no back mutation. For `R₂`, a lone `A` replicates at rate `1`, two or more `A`
replicate at rate `a`, a `B` replicates at rate `a` beside at least one `A`, and every sequence
of a cell without `A` replicates at rate `1`. A cell whose size reaches `M` divides at once:

* into many cells holding one sequence each;
* or into two cells, each sequence going independently to either one with probability `1/2`.
  A split leaving one daughter empty leaves a full cell, which divides again. The expected
  number of daughters of composition `(k, l)` from a full cell `(i, j)` is therefore
  `2 * choose i k * choose j l / (2 ^ M - 2)` for `1 ≤ k + l < M`.

The densities of the growing cells, indexed by `Cell M` (`1 ≤ i + j < M`), obey the linear system
`x' = generator mode μ a M L *ᵥ x`. The replicase is `Maintained` when some nonnegative solution
keeps the share of `A` among all sequences above a positive constant for all large times. The
maximal maintainable `L` is the greatest element of `{L | Maintained mode μ a M L}`.

The main theorem shows, for either division mode, parameters `μ` and `a` at which that maximum
differs between `M = 2` and `M = 3`. For `M = 2` a lone `A` never meets a second one, so its
lineage grows at rate `Q < 1` while sequences in cells without `A` grow at rate `1`. Only `L = 0`
is maintained. For `M = 3` an explicit positive eigenvector with eigenvalue greater than `1`
gives a solution maintaining `L = 1`, and `A` is lost once `a * Q < 1`.
-/

@[expose] public section

open Filter Topology Real Finset Matrix

namespace ReplicaseProtocell

/-- How a protocell that has reached its maximum size divides. -/
inductive DivisionMode where
  /-- Into two daughter cells; each sequence goes independently to either one. -/
  | intoTwo
  /-- Into many daughter cells holding one sequence each. -/
  | intoMany

/-- A growing protocell with maximum size `M`: `p.1` sequences `A` and `p.2` sequences `B`,
with `1 ≤ p.1 + p.2 < M`. A cell reaching size `M` divides at once, so it is not a state. -/
abbrev Cell (M : ℕ) : Type :=
  {p : Fin M × Fin M // 1 ≤ (p.1 : ℕ) + p.2 ∧ (p.1 : ℕ) + p.2 < M}

/-- The number `i` of sequences `A` in a cell. -/
def Cell.numA {M : ℕ} (s : Cell M) : ℕ := s.1.1

/-- The number `j` of sequences `B` in a cell. -/
def Cell.numB {M : ℕ} (s : Cell M) : ℕ := s.1.2

/-- Replication rate of each `A` for replicase `R₂` in a cell with `i` copies of `A`:
a lone `A` does not help itself, two or more raise every rate to `a`. -/
def rateA (a : ℝ) (i : ℕ) : ℝ := if 2 ≤ i then a else 1

/-- Replication rate of each `B` for replicase `R₂` in a cell with `i` copies of `A`. -/
def rateB (a : ℝ) (i : ℕ) : ℝ := if 1 ≤ i then a else 1

/-- Expected number of growing cells of composition `(k, l)` made from a cell that has just
reached composition `(i, j)` with `i + j ≤ M`: the cell itself while `i + j < M`, and its
daughters once `i + j = M`. Only growing cells `1 ≤ k + l < M` are counted: the value is `0`
for an empty or a full target `(k, l)`, and for an overfull `(i, j)`. -/
noncomputable def offspring (mode : DivisionMode) (M i j k l : ℕ) : ℝ :=
  if 1 ≤ k + l ∧ k + l < M ∧ i + j ≤ M then
    if i + j < M then (if i = k ∧ j = l then 1 else 0) else
      match mode with
      | .intoMany =>
          (if k = 1 ∧ l = 0 then (i : ℝ) else 0) + (if k = 0 ∧ l = 1 then (j : ℝ) else 0)
      | .intoTwo => 2 * ((i.choose k : ℝ) * (j.choose l : ℝ)) / (2 ^ (i + j) - 2)
  else 0

/-- Generator of the linear cell-density dynamics: the entry `(s', s)` is the rate at which
cells `s'` arise from one cell `s`, less its total event rate when `s' = s`. An `A` copies
without losing activity with probability `Q = (1 - μ) ^ L`. -/
noncomputable def generator (mode : DivisionMode) (μ a : ℝ) (M L : ℕ) :
    Matrix (Cell M) (Cell M) ℝ := fun s' s =>
  (s.numA : ℝ) * rateA a s.numA * (1 - μ) ^ L *
      offspring mode M (s.numA + 1) s.numB s'.numA s'.numB
    + ((s.numA : ℝ) * rateA a s.numA * (1 - (1 - μ) ^ L) + (s.numB : ℝ) * rateB a s.numA) *
      offspring mode M s.numA (s.numB + 1) s'.numA s'.numB
    - if s' = s then (s.numA : ℝ) * rateA a s.numA + (s.numB : ℝ) * rateB a s.numA else 0

/-- A population trajectory: nonnegative cell densities solving `x' = generator *ᵥ x` for
`t ≥ 0`. -/
def IsTrajectory (mode : DivisionMode) (μ a : ℝ) (M L : ℕ) (x : ℝ → Cell M → ℝ) : Prop :=
  ∀ t, 0 ≤ t → (∀ s, 0 ≤ x t s) ∧ HasDerivAt x (generator mode μ a M L *ᵥ x t) t

/-- Share of sequences `A` among all sequences of a population of cells. -/
noncomputable def replicaseShare {M : ℕ} (v : Cell M → ℝ) : ℝ :=
  (∑ s, (s.numA : ℝ) * v s) / ∑ s, ((s.numA : ℝ) + s.numB) * v s

/-- The sequences `A` are maintained: along some population trajectory their share stays
above a positive constant for all large times. -/
def Maintained (mode : DivisionMode) (μ a : ℝ) (M L : ℕ) : Prop :=
  ∃ x, IsTrajectory mode μ a M L x ∧ ∃ c > 0, ∀ᶠ t in atTop, c ≤ replicaseShare (x t)

/-! ### Growth bounds along trajectories -/

private lemma le_exp_mul_of_hasDerivAt {f f' : ℝ → ℝ} {r : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hle : ∀ t, 0 ≤ t → f' t ≤ r * f t)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ exp (r * t) * f 0 := by
  set g : ℝ → ℝ := fun u => exp (-(r * u)) * f u with hg
  have hgd : ∀ u, 0 ≤ u → HasDerivAt g (exp (-(r * u)) * (f' u - r * f u)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => exp (-(r * u))) (exp (-(r * u)) * (-(r * 1))) u :=
      ((hasDerivAt_id' u).const_mul r).neg.exp
    convert h1.mul (hf u hu) using 1
    ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro u hu
      exact (hgd u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact (hgd u (le_of_lt hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hgd u hu.le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [hle u hu.le])
  have h0 := hanti Set.self_mem_Ici (Set.mem_Ici.2 ht) ht
  simp only [hg, mul_zero, neg_zero, exp_zero, one_mul] at h0
  have hexp : exp (r * t) * exp (-(r * t)) = 1 := by
    rw [← exp_add]
    simp
  calc f t = exp (r * t) * (exp (-(r * t)) * f t) := by rw [← mul_assoc, hexp, one_mul]
    _ ≤ exp (r * t) * f 0 := mul_le_mul_of_nonneg_left h0 (exp_pos _).le

private lemma hasDerivAt_weighted {M : ℕ} (G : Matrix (Cell M) (Cell M) ℝ) (w : Cell M → ℝ)
    {x : ℝ → Cell M → ℝ} {t : ℝ} (hx : HasDerivAt x (G *ᵥ x t) t) :
    HasDerivAt (fun u => ∑ s, w s * x u s) (∑ s, x t s * ∑ s', w s' * G s' s) t := by
  have h : HasDerivAt (fun u => ∑ s, w s * x u s) (∑ s', w s' * (G *ᵥ x t) s') t :=
    HasDerivAt.fun_sum fun s' _ => (hasDerivAt_pi.1 hx s').const_mul (w s')
  convert h using 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma weighted_le {M : ℕ} (G : Matrix (Cell M) (Cell M) ℝ) (w : Cell M → ℝ) (r : ℝ)
    (hcol : ∀ s, ∑ s', w s' * G s' s ≤ r * w s) {x : ℝ → Cell M → ℝ}
    (hx : ∀ t, 0 ≤ t → (∀ s, 0 ≤ x t s) ∧ HasDerivAt x (G *ᵥ x t) t) {t : ℝ} (ht : 0 ≤ t) :
    ∑ s, w s * x t s ≤ exp (r * t) * ∑ s, w s * x 0 s := by
  refine le_exp_mul_of_hasDerivAt (f' := fun u => ∑ s, x u s * ∑ s', w s' * G s' s)
    (fun u hu => hasDerivAt_weighted G w (hx u hu).2) (fun u hu => ?_) ht
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  calc x u s * ∑ s', w s' * G s' s ≤ x u s * (r * w s) :=
        mul_le_mul_of_nonneg_left (hcol s) ((hx u hu).1 s)
    _ = r * (w s * x u s) := by ring

/-- If every cell makes `A` at rate at most `r < 1` per `A` it holds, while every cell makes
sequences at rate at least its size, then the replicase is not maintained. -/
private lemma not_maintained_of_columns {mode : DivisionMode} {μ a : ℝ} {M L : ℕ} (r : ℝ)
    (hr : r < 1)
    (hA : ∀ s : Cell M, ∑ s', (s'.numA : ℝ) * generator mode μ a M L s' s ≤ r * s.numA)
    (hT : ∀ s : Cell M, ((s.numA : ℝ) + s.numB) ≤
      ∑ s', ((s'.numA : ℝ) + s'.numB) * generator mode μ a M L s' s) :
    ¬ Maintained mode μ a M L := by
  rintro ⟨x, hx, c, hc, hev⟩
  set N : ℝ → ℝ := fun t => ∑ s, (s.numA : ℝ) * x t s with hNdef
  set T : ℝ → ℝ := fun t => ∑ s, ((s.numA : ℝ) + s.numB) * x t s with hTdef
  have hN : ∀ t, 0 ≤ t → N t ≤ exp (r * t) * N 0 := fun t ht => weighted_le _ _ r hA hx ht
  have hT' : ∀ t, 0 ≤ t → exp (1 * t) * T 0 ≤ T t := by
    intro t ht
    have h := weighted_le _ (fun s => -((s.numA : ℝ) + s.numB)) 1 (fun s => by
      have := hT s
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith) hx ht
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg] at h
    linarith
  have hN0 : ∀ t, 0 ≤ t → 0 ≤ N t := fun t ht =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) ((hx t ht).1 s)
  have hNT0 : N 0 ≤ T 0 := Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (by simp) ((hx 0 le_rfl).1 s)
  have hbound : ∀ t, 0 ≤ t → replicaseShare (x t) ≤ N 0 / T 0 * exp ((r - 1) * t) := by
    intro t ht
    change N t / T t ≤ _
    rcases eq_or_lt_of_le ((hN0 0 le_rfl).trans hNT0) with h0 | h0
    · have hN00 : N 0 = 0 := le_antisymm (by linarith) (hN0 0 le_rfl)
      rw [← h0, div_zero, zero_mul]
      have hNt : N t ≤ 0 := by simpa [hN00] using hN t ht
      exact div_nonpos_of_nonpos_of_nonneg hNt (le_trans (by rw [← h0, mul_zero]) (hT' t ht))
    · have hTt : 0 < T t := lt_of_lt_of_le (by positivity) (hT' t ht)
      rw [div_le_iff₀ hTt]
      have he : exp (r * t) = exp ((r - 1) * t) * exp (1 * t) := by
        rw [← exp_add]
        ring_nf
      calc N t ≤ exp (r * t) * N 0 := hN t ht
        _ = N 0 / T 0 * exp ((r - 1) * t) * (exp (1 * t) * T 0) := by
            rw [he]
            field_simp
        _ ≤ N 0 / T 0 * exp ((r - 1) * t) * T t :=
            mul_le_mul_of_nonneg_left (hT' t ht)
              (mul_nonneg (div_nonneg (hN0 0 le_rfl) h0.le) (exp_pos _).le)
  have hlim : Tendsto (fun t => N 0 / T 0 * exp ((r - 1) * t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t => exp ((r - 1) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using h.const_mul (N 0 / T 0)
  obtain ⟨t, h1, h2, h3⟩ :=
    ((hlim.eventually (gt_mem_nhds hc)).and (hev.and (eventually_ge_atTop 0))).exists
  linarith [hbound t h3]

/-- A nonnegative eigenvector with positive share of `A` gives a maintaining trajectory. -/
private lemma maintained_of_eigen {mode : DivisionMode} {μ a : ℝ} {M L : ℕ}
    (v : Cell M → ℝ) (r : ℝ) (hv : ∀ s, 0 ≤ v s)
    (heig : generator mode μ a M L *ᵥ v = r • v) (hshare : 0 < replicaseShare v) :
    Maintained mode μ a M L := by
  refine ⟨fun t => exp (r * t) • v, fun t _ => ⟨fun s => ?_, ?_⟩, replicaseShare v, hshare, ?_⟩
  · simpa using mul_nonneg (exp_pos (r * t)).le (hv s)
  · have h := ((hasDerivAt_id' t).const_mul r).exp.smul_const v
    convert h using 1
    rw [Matrix.mulVec_smul, heig, smul_smul, mul_one, mul_comm]
  · refine Eventually.of_forall fun t => le_of_eq ?_
    have hsum : ∀ f : Cell M → ℝ,
        ∑ s, f s * (exp (r * t) • v) s = exp (r * t) * ∑ s, f s * v s := fun f => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    unfold replicaseShare
    rw [hsum, hsum, mul_div_mul_left _ _ (exp_pos _).ne']

/-! ### Maximum size `M = 2` -/

private lemma univ_cell_two :
    (Finset.univ : Finset (Cell 2)) = {⟨(1, 0), by decide⟩, ⟨(0, 1), by decide⟩} := by
  decide

private lemma forall_cell_two {P : Cell 2 → Prop} (h10 : P ⟨(1, 0), by decide⟩)
    (h01 : P ⟨(0, 1), by decide⟩) : ∀ s, P s := by
  intro s
  have hs := Finset.mem_univ s
  rw [univ_cell_two] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> assumption

private lemma sum_cell_two (f : Cell 2 → ℝ) :
    ∑ s, f s = f ⟨(1, 0), by decide⟩ + f ⟨(0, 1), by decide⟩ := by
  rw [univ_cell_two, Finset.sum_pair (by decide)]

private lemma maintained_two_zero (mode : DivisionMode) (μ a : ℝ) :
    Maintained mode μ a 2 0 := by
  refine maintained_of_eigen (fun s => (s.numA : ℝ)) 1 (fun s => Nat.cast_nonneg _) ?_ ?_
  · funext s
    revert s
    refine forall_cell_two ?_ ?_ <;>
      cases mode <;>
      norm_num [Matrix.mulVec, dotProduct, sum_cell_two, generator, offspring, rateA, rateB,
        Cell.numA, Cell.numB]
  · simp [replicaseShare, sum_cell_two, Cell.numA, Cell.numB]

private lemma not_maintained_two (mode : DivisionMode) {μ a : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    {L : ℕ} (hL : 1 ≤ L) : ¬ Maintained mode μ a 2 L := by
  have hQ : (1 - μ) ^ L < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  refine not_maintained_of_columns ((1 - μ) ^ L) hQ ?_ ?_ <;>
    refine forall_cell_two ?_ ?_ <;>
    cases mode <;>
    simp [sum_cell_two, generator, offspring, rateA, rateB, Cell.numA, Cell.numB] <;>
    norm_num <;> nlinarith

/-! ### Maximum size `M = 3` -/

private lemma univ_cell_three :
    (Finset.univ : Finset (Cell 3)) = {⟨(1, 0), by decide⟩, ⟨(0, 1), by decide⟩,
      ⟨(2, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(0, 2), by decide⟩} := by
  decide

private lemma forall_cell_three {P : Cell 3 → Prop} (h10 : P ⟨(1, 0), by decide⟩)
    (h01 : P ⟨(0, 1), by decide⟩) (h20 : P ⟨(2, 0), by decide⟩)
    (h11 : P ⟨(1, 1), by decide⟩) (h02 : P ⟨(0, 2), by decide⟩) : ∀ s, P s := by
  intro s
  have hs := Finset.mem_univ s
  rw [univ_cell_three] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma sum_cell_three (f : Cell 3 → ℝ) :
    ∑ s, f s = f ⟨(1, 0), by decide⟩ + (f ⟨(0, 1), by decide⟩ + (f ⟨(2, 0), by decide⟩ +
      (f ⟨(1, 1), by decide⟩ + f ⟨(0, 2), by decide⟩))) := by
  rw [univ_cell_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

private lemma not_maintained_three (mode : DivisionMode) {μ a : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    (ha : 1 < a) {L : ℕ} (hQa : (1 - μ) ^ L * a < 1) : ¬ Maintained mode μ a 3 L := by
  have hQ0 : 0 ≤ (1 - μ) ^ L := pow_nonneg (by linarith) L
  have hQ1 : (1 - μ) ^ L ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine not_maintained_of_columns ((1 - μ) ^ L * a) hQa ?_ ?_ <;>
    refine forall_cell_three ?_ ?_ ?_ ?_ ?_ <;>
    cases mode <;>
    simp [sum_cell_three, generator, offspring, rateA, rateB, Cell.numA, Cell.numB,
      Nat.choose] <;>
    norm_num <;> nlinarith

/-- Positive eigenvector, eigenvalue `3/2`, for division into many with
`μ = 2/17`, `a = 23/2`, `L = 1`. -/
private def eigenMany : Fin 3 → Fin 3 → ℝ :=
  ![![0, 3500, 1000], ![9163, 77, 0], ![330, 0, 0]]

/-- Positive eigenvector, eigenvalue `15/7`, for division into two with
`μ = 1/21`, `a = 27/7`, `L = 1`. -/
private def eigenTwo : Fin 3 → Fin 3 → ℝ :=
  ![![0, 3831, 2739], ![40194, 1566, 0], ![16240, 0, 0]]

private lemma maintained_three_many : Maintained .intoMany (2 / 17) (23 / 2) 3 1 := by
  refine maintained_of_eigen (fun s => eigenMany s.1.1 s.1.2) (3 / 2) ?_ ?_ ?_
  · refine forall_cell_three ?_ ?_ ?_ ?_ ?_ <;> simp [eigenMany]
  · funext s
    revert s
    refine forall_cell_three ?_ ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mulVec, dotProduct, sum_cell_three, generator, offspring, rateA, rateB,
        Cell.numA, Cell.numB, eigenMany] <;> norm_num
  · simp [replicaseShare, sum_cell_three, Cell.numA, Cell.numB, eigenMany]
    norm_num

private lemma maintained_three_two : Maintained .intoTwo (1 / 21) (27 / 7) 3 1 := by
  refine maintained_of_eigen (fun s => eigenTwo s.1.1 s.1.2) (15 / 7) ?_ ?_ ?_
  · refine forall_cell_three ?_ ?_ ?_ ?_ ?_ <;> simp [eigenTwo]
  · funext s
    revert s
    refine forall_cell_three ?_ ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mulVec, dotProduct, sum_cell_three, generator, offspring, rateA, rateB,
        Cell.numA, Cell.numB, eigenTwo, Nat.choose] <;> norm_num
  · simp [replicaseShare, sum_cell_three, Cell.numA, Cell.numB, eigenTwo]
    norm_num

/-! ### The maximal maintainable `L` -/

private lemma isGreatest_two (mode : DivisionMode) {μ a : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) :
    IsGreatest {L | Maintained mode μ a 2 L} 0 :=
  ⟨maintained_two_zero mode μ a, fun L hL => by
    by_contra h
    exact not_maintained_two mode hμ hμ1 (by omega) hL⟩

private lemma exists_isGreatest_three (mode : DivisionMode) {μ a : ℝ} (hμ : 0 < μ)
    (hμ1 : μ < 1) (ha : 1 < a) (h1 : Maintained mode μ a 3 1) :
    ∃ n, IsGreatest {L | Maintained mode μ a 3 L} n ∧ n ≠ 0 := by
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by linarith : (0 : ℝ) < a))
    (by linarith : 1 - μ < 1)
  have hbdd : BddAbove {L | Maintained mode μ a 3 L} := by
    refine ⟨L₀, fun L hL => ?_⟩
    by_contra h
    refine not_maintained_three mode hμ hμ1 ha ?_ hL
    have hle : (1 - μ) ^ L ≤ (1 - μ) ^ L₀ :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have := mul_lt_mul_of_pos_right (lt_of_le_of_lt hle hL₀) (by linarith : (0 : ℝ) < a)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hne : Set.Nonempty {L | Maintained mode μ a 3 L} := ⟨1, h1⟩
  refine ⟨sSup {L | Maintained mode μ a 3 L},
    ⟨Nat.sSup_mem hne hbdd, fun L hL => le_csSup hbdd hL⟩, ?_⟩
  have := le_csSup hbdd h1
  omega

/-- **For `R₂`, the maximal maintainable genome length depends on `M`** (Bianconi, Zhao, Chen
and Nowak 2013, mutation–selection–cell-division model). For the altruistic replicase `R₂`,
whichever way full cells divide, there are an error rate `0 < μ < 1` and an advantage `a > 1`
and two maximum cell sizes `M, M' ≥ 2` whose maximal maintainable numbers of invariant sites
`L`, the greatest elements of `{L | Maintained mode μ a M L}`, exist and differ. -/
public theorem maxMaintainableLength_dependsOn_maxSize (mode : DivisionMode) :
    ∃ μ a : ℝ, 0 < μ ∧ μ < 1 ∧ 1 < a ∧ ∃ M M' n n' : ℕ, 2 ≤ M ∧ 2 ≤ M' ∧
      IsGreatest {L | Maintained mode μ a M L} n ∧
      IsGreatest {L | Maintained mode μ a M' L} n' ∧ n ≠ n' := by
  cases mode with
  | intoTwo =>
    obtain ⟨n, hn, hn0⟩ := exists_isGreatest_three .intoTwo (μ := 1 / 21) (a := 27 / 7)
      (by norm_num) (by norm_num) (by norm_num) maintained_three_two
    exact ⟨1 / 21, 27 / 7, by norm_num, by norm_num, by norm_num, 2, 3, 0, n, le_rfl,
      by norm_num, isGreatest_two .intoTwo (by norm_num) (by norm_num), hn, hn0.symm⟩
  | intoMany =>
    obtain ⟨n, hn, hn0⟩ := exists_isGreatest_three .intoMany (μ := 2 / 17) (a := 23 / 2)
      (by norm_num) (by norm_num) (by norm_num) maintained_three_many
    exact ⟨2 / 17, 23 / 2, by norm_num, by norm_num, by norm_num, 2, 3, 0, n, le_rfl,
      by norm_num, isGreatest_two .intoMany (by norm_num) (by norm_num), hn, hn0.symm⟩

/-! ### Checks at fixed parameters -/

/-- For division into two at `μ = 1/21` and `a = 27/7`, both maxima exist and differ: `0` for
`M = 2` and some `n' ≠ 0` for `M = 3`. -/
example : IsGreatest {L | Maintained .intoTwo (1 / 21) (27 / 7) 2 L} 0 ∧
    ∃ n', IsGreatest {L | Maintained .intoTwo (1 / 21) (27 / 7) 3 L} n' ∧ n' ≠ 0 :=
  ⟨isGreatest_two .intoTwo (by norm_num) (by norm_num),
    exists_isGreatest_three .intoTwo (by norm_num) (by norm_num) (by norm_num)
      maintained_three_two⟩

/-- For division into many at `μ = 2/17` and `a = 23/2`, both maxima exist and differ: `0` for
`M = 2` and some `n' ≠ 0` for `M = 3`. -/
example : IsGreatest {L | Maintained .intoMany (2 / 17) (23 / 2) 2 L} 0 ∧
    ∃ n', IsGreatest {L | Maintained .intoMany (2 / 17) (23 / 2) 3 L} n' ∧ n' ≠ 0 :=
  ⟨isGreatest_two .intoMany (by norm_num) (by norm_num),
    exists_isGreatest_three .intoMany (by norm_num) (by norm_num) (by norm_num)
      maintained_three_many⟩

end ReplicaseProtocell
