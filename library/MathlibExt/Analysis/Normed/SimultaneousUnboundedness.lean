/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.GDelta.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Topology.Baire.CompleteMetrizable
import MathlibExt.Analysis.Normed.Module.DualDistanceFormula
import MathlibExt.Analysis.Sequences.FiniteExtremalLimits

/-!
# Simultaneous unboundedness of operator families

A large operator supplies a witness in any ball, even in an incomplete domain.
Completeness enters when we intersect countably many of these open dense conditions.
The codomain may vary from one family to the next.
-/

open Set Filter Metric
open scoped ENNReal

namespace MathlibExt

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Open dense operator thresholds.** Let $U$ be a family of bounded linear maps between
real or complex normed spaces, with no finite upper bound on their operator norms. Then
$U$ is nonempty, the domain is nontrivial, and for every real $k\ge 0$ the set where the
pointwise supremum of the norms exceeds $k$ is open and dense. The supremum is taken in
$[0,\infty]$ and exceeding the threshold is equivalent to one operator doing so.
Completeness of the domain is not required. This result is derived here. -/
public theorem open_dense_operator_threshold {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (U : Set (E →L[𝕜] F)) (hU : ∀ C : ℝ, ∃ T ∈ U, C < ‖T‖) :
    U.Nonempty ∧ Nontrivial E ∧ ∀ k : ℝ, 0 ≤ k →
      let V := {x : E | ∃ T ∈ U, k < ‖T x‖}
      V = {x | ENNReal.ofReal k < ⨆ T : U, ENNReal.ofReal ‖T.val x‖} ∧ IsOpen V ∧ Dense V := by
  obtain ⟨S, hS, hpos⟩ := hU 0
  obtain ⟨x, _, hx⟩ := S.exists_lt_apply_of_lt_opNorm hpos
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  refine ⟨⟨S, hS⟩, ⟨x, 0, hx0⟩, fun k hk => ⟨?_, ?_, ?_⟩⟩
  · ext y
    simp only [Set.mem_ofPred_eq, lt_iSup_iff, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hk,
      Subtype.exists, exists_prop]
  · refine isOpen_iff_forall_mem_open.mpr ?_
    rintro y ⟨T, hT, hy⟩
    exact ⟨{z | k < ‖T z‖}, fun _ hz => ⟨T, hT, hz⟩,
      isOpen_lt continuous_const T.continuous.norm, hy⟩
  · refine Metric.dense_iff.mpr fun a r hr => ?_
    obtain ⟨T, hT, hlarge⟩ := hU (2 * k / r)
    by_cases ha : k < ‖T a‖
    · exact ⟨a, mem_ball_self hr, T, hT, ha⟩
    obtain ⟨u, hu, hTu⟩ := T.exists_lt_apply_of_lt_opNorm hlarge
    let w := (r : 𝕜) • u
    have hw : ‖w‖ < r := by
      dsimp only [w]
      rw [norm_smul, RCLike.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hu
    have hTw : 2 * k < ‖T w‖ := by
      dsimp only [w]
      rw [map_smul, norm_smul, RCLike.norm_of_nonneg hr.le, mul_comm r]
      exact (div_lt_iff₀ hr).mp hTu
    refine ⟨w + a, by rwa [mem_ball, dist_add_self_left], T, hT, ?_⟩
    have h := norm_sub_le (T (w + a)) (T a)
    rw [map_add, add_sub_cancel_right] at h
    rw [map_add]
    rw [two_mul] at hTw
    exact lt_of_not_ge fun hy => (hTw.trans_le h).not_ge (add_le_add hy (not_lt.mp ha))

-- Count the families, not their members. The index can itself be a set of distinct families.
private lemma unbounded_families {ι : Type*} [Countable ι] [CompleteSpace E]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    (U : ∀ i, Set (E →L[𝕜] F i)) (hU : ∀ i (C : ℝ), ∃ T ∈ U i, C < ‖T‖) :
    let V := {x : E | ∀ i (C : ℝ), ∃ T ∈ U i, C < ‖T x‖}
    IsGδ V ∧ Dense V := by
  let W (p : ι × ℕ) := {x : E | ∃ T ∈ U p.1, (p.2 : ℝ) < ‖T x‖}
  have hw (p : ι × ℕ) : IsOpen (W p) ∧ Dense (W p) :=
    ((open_dense_operator_threshold (U p.1) (hU p.1)).2.2 p.2 (by positivity)).2
  have heq : {x : E | ∀ i (C : ℝ), ∃ T ∈ U i, C < ‖T x‖} = ⋂ p, W p := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h p => h p.1 p.2, fun h i C => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt C
    obtain ⟨T, hT, hTx⟩ := h (i, k)
    exact ⟨T, hT, hk.trans hTx⟩
  dsimp only
  rw [heq]
  exact ⟨IsGδ.iInter fun p => (hw p).1.isGδ,
    dense_iInter_of_isOpen (fun p => (hw p).1) fun p => (hw p).2⟩

/-- **Simultaneous unboundedness for countably many operator families.** Let $E$ be a real
or complex Banach space and let $F_m$ be normed spaces over the same field. In each of
countably many families of bounded linear maps $E\to F_m$, suppose the operator norms are
unbounded. Then the set of vectors on which the norms of the values are unbounded in every
family is a dense $G_\delta$. The families themselves need not be countable.

For sequences $T_{m,n}$ and positive rates $r_{m,n}$ with $\|T_{m,n}\|/r_{m,n}$ unbounded
in every row, the vectors with $\limsup_n\|T_{m,n}x\|/r_{m,n}=+\infty$ in every row also
form a dense $G_\delta$. Both indices start at zero rather than one. The limit superior
is taken separately in each row.

Source: [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §0.7,
printed p. 39) (not read; unverified)][teschl2014mathematical], for the operator setting.
S. Banach and H. Steinhaus, *Sur le principe de la condensation de singularités* (1927),
Théorème I, pp. 54–55, with Lemmas 1 and 3, pp. 52–53 (not read; unverified), for
simultaneous divergence in the limsup sense. W. Rudin, *Real and Complex Analysis*, 3rd ed.,
Theorem 5.8 and proof, pp. 98–99, with the corollary to Theorem 5.6, p. 97
(not read; unverified), for the dense countable intersection for arbitrary families. -/
public theorem dense_Gdelta_simultaneously_unbounded [CompleteSpace E]
    (F : ℕ → Type*) [∀ m, NormedAddCommGroup (F m)] [∀ m, NormedSpace 𝕜 (F m)] :
    (∀ U : ∀ m, Set (E →L[𝕜] F m), (∀ m (C : ℝ), ∃ T ∈ U m, C < ‖T‖) →
      let V := {x : E | ∀ m (C : ℝ), ∃ T ∈ U m, C < ‖T x‖}
      IsGδ V ∧ Dense V) ∧
    (∀ (T : ∀ m, ℕ → E →L[𝕜] F m) (r : ℕ → ℕ → ℝ),
      (∀ m n, 0 < r m n) → (∀ m (C : ℝ), ∃ n, C < ‖T m n‖ / r m n) →
      let V := {x : E | ∀ m, limsup (fun n => (↑(‖T m n x‖ / r m n) : EReal)) atTop = ⊤}
      IsGδ V ∧ Dense V) := by
  refine ⟨fun U hU => unbounded_families U hU, ?_⟩
  intro T r hr hT
  let S (m n : ℕ) := (r m n : 𝕜)⁻¹ • T m n
  have hS (m : ℕ) (C : ℝ) : ∃ A ∈ range (S m), C < ‖A‖ := by
    obtain ⟨n, hn⟩ := hT m C
    refine ⟨S m n, mem_range_self n, ?_⟩
    simpa only [S, norm_smul, norm_inv, RCLike.norm_of_nonneg (hr m n).le,
      inv_mul_eq_div] using hn
  have heq (x : E) (m : ℕ) :
      (limsup (fun n => (↑(‖T m n x‖ / r m n) : EReal)) atTop = ⊤) ↔
        ∀ C : ℝ, ∃ A ∈ range (S m), C < ‖A x‖ := by
    rw [← not_lt_top_iff, ← Real.bddAbove_range_iff_limsup_coe_lt_top
      (fun n => ‖T m n x‖ / r m n), not_bddAbove_iff]
    simp only [Set.exists_range_iff, S, smul_apply, norm_smul, norm_inv,
      RCLike.norm_of_nonneg (hr _ _).le, inv_mul_eq_div]
  simp only [heq]
  exact unbounded_families (fun m => range (S m)) hS

open MathlibExt.Analysis.Normed.Module.DualDistanceFormula
  (exists_annihilating_apply_eq_one_norm_eq_inv_infDist)

/-- **Limits of simultaneous unboundedness.** Over the real or complex field, consider the
scalar operators that multiply by $n$ on even indices and vanish on odd indices, and the
row with the parities reversed. Both rows have unbounded operator norms at positive indices.
For each nonzero scalar the norms of its images have infinite limsup in each row, yet no
scalar has a common subsequence along which both norms tend to infinity. Index zero adds a
zero operator to each row.

In any Banach space of dimension at least two over the same field, one can assign to each
nonzero $y$ a nonzero bounded linear functional $\varphi_y$ annihilating $y$. For every
such choice the family of positive integer multiples of $\varphi_y$ has unbounded operator
norms and common kernel $\ker\varphi_y$. Uncountably many distinct families occur, and no
vector has unbounded images in all of them. Both examples are derived here. -/
public theorem limits_of_simultaneous_unboundedness :
    (let T := fun (b : Bool) (n : ℕ) => if decide (Even n) = b then
        (n : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜 else 0
     (∀ b (C : ℝ), ∃ n ≥ 1, C < ‖T b n‖) ∧
     (∀ x : 𝕜, x ≠ 0 → ∀ b, limsup (fun n => (↑‖T b n x‖ : EReal)) atTop = ⊤) ∧
     ¬∃ (x : 𝕜) (s : ℕ → ℕ), StrictMono s ∧ ∀ b, Tendsto (fun j => ‖T b (s j) x‖) atTop atTop) ∧
    (∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
      2 ≤ Module.rank 𝕜 X →
      let I := {y : X // y ≠ 0}
      let valid := fun φ : I → X →L[𝕜] 𝕜 => ∀ y : I, φ y ≠ 0 ∧ φ y y.val = 0
      (∃ φ, valid φ) ∧ ∀ φ, valid φ →
        let T := fun (y : I) (n : ℕ) => ((n + 1 : ℕ) : 𝕜) • φ y
        (∀ y (C : ℝ), ∃ n, C < ‖T y n‖) ∧
        (∀ y x, (∀ n, T y n x = 0) ↔ φ y x = 0) ∧
        ¬(Set.range (fun y => Set.range (T y))).Countable ∧
        ¬∃ x, ∀ y (C : ℝ), ∃ n, C < ‖T y n x‖) := by
  constructor
  · intro T
    have active (b : Bool) : ∃ᶠ n : ℕ in atTop, decide (Even n) = b := by
      cases b
      · simpa only [decide_eq_false_iff_not, Nat.not_even_iff_odd] using Nat.frequently_odd
      · simpa only [decide_eq_true_eq] using Nat.frequently_even
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine ⟨?_, ?_, ?_⟩
    · intro b C
      obtain ⟨n, hn, hpos, hC⟩ := ((active b).and_eventually
        ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop C))).exists
      refine ⟨n, hpos, ?_⟩
      simpa only [T, ite_eq_left hn, norm_smul, RCLike.norm_natCast, ContinuousLinearMap.norm_id,
        mul_one] using hC
    · intro x hx b
      rw [← not_lt_top_iff, ← Real.bddAbove_range_iff_limsup_coe_lt_top
        (fun n => ‖T b n x‖), not_bddAbove_iff]
      intro C
      rw [Set.exists_range_iff]
      have htx := ht.atTop_mul_const (norm_pos_iff.mpr hx)
      obtain ⟨n, hn, hC⟩ := ((active b).and_eventually (htx.eventually_gt_atTop C)).exists
      refine ⟨n, ?_⟩
      simpa only [T, ite_eq_left hn, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        RCLike.norm_natCast] using hC
    · rintro ⟨x, s, _, h⟩
      obtain ⟨j, he, ho⟩ := (((h true).eventually_gt_atTop 0).and
        ((h false).eventually_gt_atTop 0)).exists
      by_cases hj : Even (s j)
      · simp [T, hj] at ho
      · simp [T, hj] at he
  · intro X _ _ _ hdim I valid
    have hdim' := Cardinal.one_lt_two.trans_le hdim
    constructor
    · have sep (y : I) : ∃ f : X →L[𝕜] 𝕜, f ≠ 0 ∧ f y.val = 0 := by
        let L := Submodule.span 𝕜 ({y.val} : Set X)
        have hL : Module.rank 𝕜 L = 1 :=
          Module.rank_eq_one_iff_finrank_eq_one.mpr (finrank_span_singleton y.property)
        obtain ⟨z, hz⟩ := Submodule.exists_smul_notMem_of_rank_lt (hL.trans_lt hdim')
        obtain ⟨f, hf, hfz, _⟩ := exists_annihilating_apply_eq_one_norm_eq_inv_infDist
          L L.isClosed_of_finiteDimensional (hz 1 one_ne_zero)
        exact ⟨f, fun h => by simp [h] at hfz, hf _ (Submodule.mem_span_singleton_self _)⟩
      exact ⟨fun y => (sep y).choose, fun y => (sep y).choose_spec⟩
    intro φ hφ T
    have hnorm (y : I) (C : ℝ) : ∃ n, C < ‖T y n‖ := by
      have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have hm := ht.atTop_mul_const (norm_pos_iff.mpr (hφ y).1)
      obtain ⟨n, hn⟩ := (hm.eventually_gt_atTop C).exists
      exact ⟨n, by simpa only [T, norm_smul, RCLike.norm_natCast] using hn⟩
    have hker (y : I) (x : X) : (∀ n, T y n x = 0) ↔ φ y x = 0 := by
      refine ⟨fun h => ?_, fun hx n => ?_⟩
      · simpa [T] using h 0
      · simp [T, hx]
    have hnone : ¬∃ x, ∀ y (C : ℝ), ∃ n, C < ‖T y n x‖ := by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ : ∃ y : I, φ y x = 0 := by
        by_cases h : x = 0
        · obtain ⟨z, hz⟩ := rank_pos_iff_exists_ne_zero.mp (zero_lt_one.trans hdim')
          exact ⟨⟨z, hz⟩, by simp [h]⟩
        · exact ⟨⟨x, h⟩, (hφ ⟨x, h⟩).2⟩
      obtain ⟨n, hn⟩ := hx y 0
      simp [(hker y x).mpr hy n] at hn
    refine ⟨hnorm, hker, ?_, hnone⟩
    -- Apply Baire to the distinct families themselves, not the indexing vectors.
    let D := range (fun y => range (T y))
    intro hc
    have : Countable D := hc.to_subtype
    have hD (A : D) (C : ℝ) : ∃ S ∈ A.val, C < ‖S‖ := by
      obtain ⟨y, hy⟩ := A.property
      rw [← hy, Set.exists_range_iff]
      exact hnorm y C
    obtain ⟨x, hx⟩ := (unbounded_families (F := fun _ : D => 𝕜) (fun A => A.val) hD).2.nonempty
    apply hnone
    refine ⟨x, fun y C => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hx ⟨range (T y), mem_range_self y⟩ C
    exact ⟨n, hn⟩

end MathlibExt
