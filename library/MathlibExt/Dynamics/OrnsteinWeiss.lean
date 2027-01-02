/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Dynamics/OrnsteinWeiss.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `ornstein_weiss_rokhlin`:
the definitions of freeness and the integer box, and the statement of the Rokhlin lemma.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

The wanted module placed the declarations in their present namespace and revised the docstrings.
This module moves them to the proved library and supplies the proof.
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Real

/-!
# Ornstein–Weiss `ℤᵈ` Rokhlin lemma (Ornstein–Weiss, 1987)

For every dimension `d ≥ 1`, every free
measure-preserving `ℤᵈ`-action `T` on a standard Borel probability
space, every box size `N ≥ 1`, and every `ε > 0`, there is a measurable
base `B` such that the translates `T v '' B` for `v ∈ [0, N)ᵈ` are
pairwise disjoint and their union has measure at least `1 − ε`. Knill discusses this
multidimensional extension in §109 of *Some Fundamental Theorems in Mathematics*.

The action laws give each `T v` the inverse `T (-v)`. The standard Borel hypothesis
provides a countable family of measurable sets separating points.

## Proof

Let `a` be the supremum of the measures of bases for the box of side `N`. Partition a conull
set into countably many measurable sets such that the translates of each set by a large box
are disjoint. Over one partition member at a time, replace the old bases in that box by a
regular grid of new bases. The padding around the grid prevents collisions with the old towers
outside the box. Sum the resulting inequalities over finitely many partition members and let
the old base measure tend to `a`. Exhausting the partition gives `k^d ≤ (N * (k + 1))^d * a`
for each grid size `k`. Letting `k` grow gives the required tower coverage.
-/

namespace MathlibExt.Dynamics.OrnsteinWeissWanted.Dynamics

open MeasureTheory Set Filter
open scoped Pointwise

set_option linter.dupNamespace false in
/-- **Free $\mathbb{Z}^d$-action.** Let $d$ be a natural number, let $\mu$ be a measure on a
measurable space $\Omega$, and let $T$ assign to each $v \in \mathbb{Z}^d$ a map
$T_v \colon \Omega \to \Omega$. Then $T$ is free (in the Ornstein–Weiss sense) with respect to
$\mu$ if, for every nonzero $v \in \mathbb{Z}^d$, the set of points $x \in \Omega$ with
$T_v(x) = x$ has $\mu$-measure zero. -/
@[expose] public def IsFreeAction {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (T : (Fin d → ℤ) → Ω → Ω) : Prop :=
  ∀ v : Fin d → ℤ, v ≠ 0 → μ {x | T v x = x} = 0

set_option linter.dupNamespace false in
/-- **Integer box.** For natural numbers $d$ and $N$, the integer box $[0, N)^d$ is the finite set
of vectors $v \in \mathbb{Z}^d$ with $0 \le v_i < N$ for every coordinate $i$. -/
@[expose] public noncomputable def boxShape (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Ico (0 : ℤ) (N : ℤ))

private abbrev Lattice (d : ℕ) := Fin d → ℤ

section Action

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} [AddAction (Lattice d) Ω]

private def Packs (F : Finset (Lattice d)) (B : Set Ω) : Prop :=
  (F : Set (Lattice d)).PairwiseDisjoint (· +ᵥ B)

variable [MeasurableConstVAdd (Lattice d) Ω]

private theorem measurable_region (F : Finset (Lattice d)) {B : Set Ω} (hB : MeasurableSet B) :
    MeasurableSet ((F : Set (Lattice d)) +ᵥ B) :=
  iUnion_vadd_set (F : Set (Lattice d)) B ▸ F.measurableSet_biUnion fun v _ ↦ hB.const_vadd v

private theorem real_region [IsProbabilityMeasure μ] [VAddInvariantMeasure (Lattice d) Ω μ]
    {F : Finset (Lattice d)} {B : Set Ω} (hB : MeasurableSet B) (hp : Packs F B) :
    μ.real ((F : Set (Lattice d)) +ᵥ B) = F.card * μ.real B := by
  have h := measureReal_biUnion_finset (μ := μ) hp fun v _ ↦ hB.const_vadd v
  simpa [Measure.real, measure_vadd, ← iUnion_vadd_set] using h

/-- A countable measurable partition of a conull set into bases of disjoint finite towers. -/
private theorem partition [StandardBorelSpace Ω]
    (hf : IsFreeAction μ fun (v : Lattice d) x ↦ v +ᵥ x) (Q : Finset (Lattice d)) :
    ∃ E : ℕ → Set Ω, (∀ i, MeasurableSet (E i)) ∧ Pairwise (Function.onFun Disjoint E) ∧
      (∀ i, Packs Q (E i)) ∧ ∀ᵐ x ∂μ, x ∈ ⋃ i, E i := by
  classical
  let := upgradeStandardBorel Ω
  obtain ⟨U, hU⟩ := TopologicalSpace.exists_seq_basis Ω
  have hm i : MeasurableSet (U i) := (hU.isOpen (mem_range_self i)).measurableSet
  let D := (Q - Q).erase 0
  let V i := U i \ ⋃ g ∈ D, (g +ᵥ ·) ⁻¹' U i
  have hV i : MeasurableSet (V i) := (hm i).diff (.iUnion fun g ↦
    .iUnion fun _ ↦ measurable_const_vadd g (hm i))
  refine ⟨disjointed V, MeasurableSet.disjointed hV, disjoint_disjointed V, ?_, ?_⟩
  · intro i v hv w hw hvw
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy : (v - w) +ᵥ x = y := by
      rw [sub_eq_neg_add, add_vadd]
      exact neg_vadd_eq_iff.mpr he.symm
    have hg : v - w ∈ D := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hvw, Finset.sub_mem_sub hv hw⟩
    have hx' := disjointed_le V i hx
    have hy' := disjointed_le V i hy
    exact hx'.2 (mem_iUnion₂.mpr ⟨v - w, hg, by simpa only [mem_preimage, hxy] using hy'.1⟩)
  · rw [iUnion_disjointed]
    have hfree : ∀ᵐ x ∂μ, ∀ g : Lattice d, g ≠ 0 → g +ᵥ x ≠ x :=
      ae_all_iff.mpr fun g ↦ eventually_imp_distrib_left.mpr fun hg ↦
        measure_eq_zero_iff_ae_notMem.mp (hf g hg)
    filter_upwards [hfree] with x hx
    let F := D.image (· +ᵥ x)
    have hxF : x ∈ (F : Set Ω)ᶜ := by
      rintro h
      obtain ⟨g, hg, he⟩ := Finset.mem_image.mp h
      exact hx g (Finset.mem_erase.mp hg).1 he
    obtain ⟨_, ⟨i, rfl⟩, hi, hsub⟩ := hU.exists_subset_of_mem_open hxF
      F.finite_toSet.isClosed.isOpen_compl
    refine mem_iUnion.mpr ⟨i, hi, ?_⟩
    intro h
    obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h
    exact hsub hxg (Finset.mem_image_of_mem _ hg)

/-- The tile `F` contains `0`, and its translates by distinct offsets in `P` are disjoint. The box
`Q` contains `u + p - v` for all `u, v ∈ F` and `p ∈ P`, so it contains these translates and the
base of any old tile that could meet one of them. -/
private structure Grid (F P Q : Finset (Lattice d)) : Prop where
  zero : 0 ∈ F
  trim : ∀ u ∈ F, ∀ p ∈ P, ∀ v ∈ F, u + p - v ∈ Q
  unique : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ p ∈ P, ∀ r ∈ P, u + p ≠ v + r

/-- If `F`, `P` and `Q` form a `Grid`, then `u + p ∈ Q` for every `u ∈ F` and `p ∈ P`. -/
private theorem Grid.inside {F P Q : Finset (Lattice d)} (g : Grid F P Q) {u p : Lattice d}
    (hu : u ∈ F) (hp : p ∈ P) : u + p ∈ Q := by
  simpa using g.trim u hu p hp 0 g.zero

omit [MeasurableSpace Ω] [MeasurableConstVAdd (Lattice d) Ω] in
/-- Replace the old bases in the padded box by a regular grid of new bases. -/
private theorem replace_packs {F P Q : Finset (Lattice d)} (g : Grid F P Q) {B E : Set Ω}
    (hB : Packs F B) (hE : Packs Q E) :
    Packs F ((B \ ((Q : Set (Lattice d)) +ᵥ E)) ∪ ((P : Set (Lattice d)) +ᵥ E)) := by
  have cross {u v : Lattice d} (hu : u ∈ F) (hv : v ∈ F) {x y : Ω}
      (hx : x ∉ (Q : Set (Lattice d)) +ᵥ E) (hy : y ∈ (P : Set (Lattice d)) +ᵥ E)
      (eq : u +ᵥ x = v +ᵥ y) : False := by
    obtain ⟨p, hp, z, hz, rfl⟩ := hy
    refine hx ⟨v + p - u, g.trim v hv p hp u hu, z, hz, ?_⟩
    simp only [sub_eq_neg_add, add_vadd, ← eq, neg_vadd_vadd]
  intro u hu v hv huv
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp (hB hu hv huv) ⟨x, hx.1, rfl⟩ ⟨y, hy.1, he⟩
  · exact cross hu hv hx.2 hy he.symm
  · exact cross hv hu hy.2 hx he
  · obtain ⟨p, hp, z, hz, rfl⟩ := hx
    obtain ⟨r, hr, t, ht, rfl⟩ := hy
    simp only [← add_vadd] at he
    exact Set.disjoint_left.mp (hE (g.inside hu hp) (g.inside hv hr)
      (g.unique u hu v hv huv p hp r hr)) ⟨z, hz, rfl⟩ ⟨t, ht, he⟩

variable (μ) in
private def masses (F : Finset (Lattice d)) : Set ℝ :=
  {r | ∃ B : Set Ω, MeasurableSet B ∧ Packs F B ∧ μ.real B = r}

omit [MeasurableConstVAdd (Lattice d) Ω] in
private theorem zero_mass (F : Finset (Lattice d)) : 0 ∈ masses μ F :=
  ⟨∅, .empty, fun _ _ _ _ _ ↦ by simp, by simp⟩

variable [IsProbabilityMeasure μ]

omit [MeasurableConstVAdd (Lattice d) Ω] in
private theorem bounded_masses (F : Finset (Lattice d)) : BddAbove (masses μ F) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨B, _, _, rfl⟩
  simp

/-- The gain in base measure is at most the gap to the supremum. -/
private theorem replace_bound [VAddInvariantMeasure (Lattice d) Ω μ]
    {F P Q : Finset (Lattice d)} (g : Grid F P Q) {B E : Set Ω}
    (hB : MeasurableSet B) (hF : Packs F B) (hE : MeasurableSet E) (hQ : Packs Q E) :
    P.card * μ.real E ≤ (sSup (masses μ F) - μ.real B) +
      μ.real (B ∩ ((Q : Set (Lattice d)) +ᵥ E)) := by
  let R := (Q : Set (Lattice d)) +ᵥ E
  let S := (P : Set (Lattice d)) +ᵥ E
  have hR : MeasurableSet R := measurable_region Q hE
  have hS : MeasurableSet S := measurable_region P hE
  have hPQ : P ⊆ Q := fun p hp ↦ by simpa using g.inside g.zero hp
  have hSR : S ⊆ R := vadd_subset_vadd_right (Finset.coe_subset.mpr hPQ)
  have hd : Disjoint (B \ R) S := Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 (hSR hy)
  have hsup := le_csSup (bounded_masses F) (show μ.real ((B \ R) ∪ S) ∈ masses μ F from
    ⟨_, (hB.diff hR).union hS, replace_packs g hF hQ, rfl⟩)
  rw [measureReal_union hd hS] at hsup
  have hmass : μ.real S = P.card * μ.real E := real_region hE
    (hQ.subset (Finset.coe_subset.mpr hPQ))
  have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := B) hR
  change _ ≤ _ + μ.real (B ∩ R)
  linarith

/-- Across disjoint classes of centers each translate charges the old base at most once. -/
private theorem sum_inter_region (Q : Finset (Lattice d)) (B : Set Ω) {E : ℕ → Set Ω}
    (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Function.onFun Disjoint E)) (I : Finset ℕ) :
    ∑ i ∈ I, μ.real (B ∩ ((Q : Set (Lattice d)) +ᵥ E i)) ≤ Q.card * μ.real B := by
  classical
  calc
    _ ≤ ∑ i ∈ I, ∑ q ∈ Q, μ.real (B ∩ (q +ᵥ E i)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [← iUnion_vadd_set, inter_iUnion, Finset.mem_coe] using
        measureReal_biUnion_finset_le (μ := μ) Q (fun q ↦ B ∩ (q +ᵥ E i))
    _ = ∑ q ∈ Q, ∑ i ∈ I, μ.real (B ∩ (q +ᵥ E i)) := Finset.sum_comm
    _ ≤ ∑ _q ∈ Q, μ.real B := by
      apply Finset.sum_le_sum
      intro q _
      simpa [measureReal_restrict_apply, (hm _).const_vadd q, inter_comm B] using
        sum_measureReal_le_measureReal_univ (μ := μ.restrict B) (s := I)
          (t := (q +ᵥ E ·)) (fun i _ ↦ (hm i).const_vadd q)
          (fun i _ j _ hij ↦ disjoint_vadd_set.mpr (hd hij))
    _ = _ := by simp

/-- Average the replacements over a partition, letting the old base approach the supremum. -/
private theorem grid_bound [StandardBorelSpace Ω] [VAddInvariantMeasure (Lattice d) Ω μ]
    (hf : IsFreeAction μ fun (v : Lattice d) x ↦ v +ᵥ x)
    {F P Q : Finset (Lattice d)} (g : Grid F P Q) :
    (P.card : ℝ) ≤ Q.card * sSup (masses μ F) := by
  classical
  obtain ⟨E, hm, hd, hp, hfull⟩ := partition (μ := μ) hf Q
  obtain ⟨r, _, hr, hmem⟩ := exists_seq_tendsto_sSup ⟨_, zero_mass (μ := μ) F⟩ (bounded_masses F)
  let a := sSup (masses μ F)
  have hfin (I : Finset ℕ) : P.card * (∑ i ∈ I, μ.real (E i)) ≤ Q.card * a := by
    have hlim := ((tendsto_const_nhds (x := a)).sub hr).const_mul (I.card : ℝ)
    have H (n : ℕ) : P.card * (∑ i ∈ I, μ.real (E i)) ≤
        I.card * (a - r n) + Q.card * r n := by
      obtain ⟨B, hB, hF, he⟩ := hmem n
      rw [← he, Finset.mul_sum]
      calc
        _ ≤ ∑ i ∈ I, ((a - μ.real B) + μ.real (B ∩ ((Q : Set (Lattice d)) +ᵥ E i))) :=
          Finset.sum_le_sum fun i _ ↦ replace_bound g hB hF (hm i) (hp i)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact sum_inter_region Q B hm hd I
    simpa [a] using ge_of_tendsto' (hlim.add (hr.const_mul (Q.card : ℝ))) H
  have hμ : μ (⋃ i, E i) = 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_congr (ae_eq_univ.mpr hfull)
  have hsum : HasSum (fun i ↦ μ.real (E i)) 1 := by
    have H := (summable_measure_toReal (μ := μ) hm hd).hasSum
    simp only [Measure.real] at H
    rwa [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ (E i)),
      ← measure_iUnion hd hm, hμ, ENNReal.toReal_one] at H
  simpa using le_of_tendsto' (hsum.tendsto_sum_nat.const_mul (P.card : ℝ))
    (fun n ↦ hfin (Finset.range n))

private theorem mem_box {d n : ℕ} {v : Lattice d} :
    v ∈ boxShape d n ↔ ∀ i, 0 ≤ v i ∧ v i < n := by
  simp [boxShape]

private theorem card_box (d n : ℕ) : (boxShape d n).card = n ^ d := by
  simp [boxShape, Fintype.card_piFinset, Int.card_Ico]

/-- Put a grid of side length `k` inside a box padded by one tile width.
Reduction modulo `N` recovers the floor of each small tile. -/
private theorem box_grid (d N k : ℕ) (hN : 1 ≤ N) :
    ∃ P : Finset (Lattice d), P.card = k ^ d ∧
      Grid (boxShape d N) P (boxShape d (N * (k + 1))) := by
  classical
  let f (z : Lattice d) : Lattice d := fun i ↦ N * (z i + 1)
  let P := (boxShape d k).image f
  have pos : 0 < (N : ℤ) := by exact_mod_cast hN
  have inj : Function.Injective f := fun z w h ↦ funext fun i ↦ by
    simpa [f, Nat.ne_of_gt hN] using congrFun h i
  have bounds {p : Lattice d} (hp : p ∈ P) (i : Fin d) :
      N ≤ p i ∧ p i ≤ (N : ℤ) * k := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hi := mem_box.mp hz i
    change N ≤ (N : ℤ) * (z i + 1) ∧ (N : ℤ) * (z i + 1) ≤ N * k
    constructor
    · simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ z i + 1 by omega) pos.le
    · exact mul_le_mul_of_nonneg_left (by omega) pos.le
  refine ⟨P, (Finset.card_image_of_injective _ inj).trans (card_box d k), ?_⟩
  constructor
  · exact mem_box.mpr fun _ ↦ ⟨le_rfl, pos⟩
  · intro u hu p hp v hv
    apply mem_box.mpr
    intro i
    have := bounds hp i
    have := mem_box.mp hu i
    have := mem_box.mp hv i
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_one]
    omega
  · intro u hu v hv huv p hp r hr eq
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hr
    apply huv
    funext i
    have hi := congrArg (fun g : Lattice d ↦ g i % N) eq
    simpa only [Pi.add_apply, f, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (mem_box.mp hu i).1 (mem_box.mp hu i).2,
      Int.emod_eq_of_lt (mem_box.mp hv i).1 (mem_box.mp hv i).2] using hi

private theorem full_density [StandardBorelSpace Ω] [VAddInvariantMeasure (Lattice d) Ω μ]
    (hf : IsFreeAction μ fun (v : Lattice d) x ↦ v +ᵥ x) (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ (N : ℝ) ^ d * sSup (masses μ (boxShape d N)) := by
  let a := sSup (masses μ (boxShape d N))
  have H (k : ℕ) : ((k : ℝ) / (k + 1)) ^ d ≤ (N : ℝ) ^ d * a := by
    obtain ⟨P, hP, g⟩ := box_grid d N k hN
    have h := grid_bound hf g
    rw [hP, card_box] at h
    push_cast at h
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc
      _ ≤ _ := h
      _ = _ := by rw [mul_pow]; ring
  simpa using le_of_tendsto' ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow d) H

end Action

set_option linter.dupNamespace false in
/-- **Ornstein–Weiss Rokhlin lemma for $\mathbb{Z}^d$-actions.** Let $d \ge 1$, let $\Omega$ be a
standard Borel space with a probability measure $\mu$, and let $T$ assign to each
$v \in \mathbb{Z}^d$ a map $T_v \colon \Omega \to \Omega$ such that $T_0$ is the identity,
$T_{u + v} = T_u \circ T_v$ for all $u, v \in \mathbb{Z}^d$, every $T_v$ is measure preserving
for $\mu$, and the action is free (for every $v \ne 0$ the set of fixed points of $T_v$ has
$\mu$-measure zero). Then for every integer $N \ge 1$ and every $\varepsilon \in (0, \infty]$
there is a measurable set $B \subseteq \Omega$ such that the images $T_v(B)$, for $v$ in the
integer box $[0, N)^d$, are pairwise disjoint and their union has measure at least
$1 - \varepsilon$.

Source: D. S. Ornstein and B. Weiss, *Entropy and isomorphism theorems for actions of amenable
groups*, J. Anal. Math. 48 (1987), 1-141. Listed as §109 in O. Knill, *Some Fundamental Theorems
in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
Via leanprover/lean-eval@38361be, problem `ornstein_weiss_rokhlin`. -/
public theorem ornstein_weiss_rokhlin {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    {d : ℕ} (_hd : 1 ≤ d) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : (Fin d → ℤ) → Ω → Ω)
    (_hid : ∀ x, T 0 x = x)
    (_hT : ∀ v, MeasurePreserving (T v) μ μ)
    (_hgrp : ∀ u v x, T (u + v) x = T u (T v x))
    (_hfree : IsFreeAction μ T)
    (N : ℕ) (_hN : 1 ≤ N) {ε : ENNReal} (_hε : 0 < ε) :
    ∃ B : Set Ω,
      MeasurableSet B ∧
      ((boxShape d N : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)).PairwiseDisjoint
        (fun v => T v '' B) ∧
      μ (⋃ v ∈ boxShape d N, T v '' B) ≥ 1 - ε := by
  classical
  let : AddAction (Lattice d) Ω := { vadd := T, zero_vadd := _hid, add_vadd := _hgrp }
  have : MeasurableConstVAdd (Lattice d) Ω := ⟨fun v ↦ (_hT v).measurable⟩
  have : VAddInvariantMeasure (Lattice d) Ω μ :=
    ⟨fun v _ hs ↦ (_hT v).measure_preimage hs.nullMeasurableSet⟩
  let F := boxShape d N
  by_cases hε : ε < 1
  · have h : 0 < ε.toReal := ENNReal.toReal_pos _hε.ne' (hε.trans ENNReal.one_lt_top).ne
    have hn : 0 < (N : ℝ) := by exact_mod_cast _hN
    have hpow : 0 < (N : ℝ) ^ d := pow_pos hn d
    have hsup : (1 - ε.toReal) / (N : ℝ) ^ d < sSup (masses μ F) := by
      apply (div_lt_iff₀ hpow).mpr
      rw [mul_comm]
      exact (sub_lt_self 1 h).trans_le (full_density _hfree N _hN)
    obtain ⟨_, ⟨B, hB, hp, rfl⟩, hm⟩ := exists_lt_of_lt_csSup ⟨_, zero_mass F⟩ hsup
    refine ⟨B, hB, hp, ?_⟩
    apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top μ _)).mp
    change (1 - ε).toReal ≤ μ.real (⋃ v ∈ (F : Set (Lattice d)), v +ᵥ B)
    rw [iUnion_vadd_set, ENNReal.toReal_sub_of_le hε.le ENNReal.one_ne_top, ENNReal.toReal_one,
      real_region hB hp, card_box, Nat.cast_pow, mul_comm]
    exact ((div_lt_iff₀ hpow).mp hm).le
  · refine ⟨∅, .empty, ?_, ?_⟩
    · intro _ _ _ _ _
      simp
    · simp [tsub_eq_zero_of_le (le_of_not_gt hε)]

end MathlibExt.Dynamics.OrnsteinWeissWanted.Dynamics
