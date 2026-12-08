/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.LaplacianScore
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zero-eigenvalue multiplicity and bipartiteness of the normalized connectome Laplacian

For a weighted undirected structural connectome with positive nodal strengths, the
zero-eigenvalue multiplicity of its symmetric normalized Laplacian equals the number of
connected components, and the top eigenvalue hits `2` if and only if some component is
bipartite.
-/

namespace Connectome

open Matrix
open scoped InnerProductSpace

/-- The positive-weight connectome graph: the simple graph on the regions whose edges join
distinct regions of strictly positive weight. -/
def posWeightGraph {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    SimpleGraph V :=
  EndpointMapMultigraph.underlyingGraph (fun p : { p : V × V // 0 < W p.1 p.2 } => p.val.1)
    fun p => p.val.2

/-- A connected component of the positive-weight connectome graph is bipartite when its
regions split into two nonempty disjoint sets covering exactly the component, with every
positive-weight pair running strictly between the two sets. -/
def IsBipartiteComponent {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (c : (posWeightGraph W).ConnectedComponent) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (∀ v, v ∈ A ∨ v ∈ B ↔ (posWeightGraph W).connectedComponentMk v = c) ∧
    ∀ u v, 0 < W u v → (u ∈ A → v ∈ B) ∧ (u ∈ B → v ∈ A)

private lemma posWeightGraph_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hdiag : ∀ i, W i i = 0) {u v : V} :
    (posWeightGraph W).Adj u v ↔ 0 < W u v := by
  rw [posWeightGraph, EndpointMapMultigraph.underlyingGraph_adj]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, hab⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact hab
    · rwa [hW.apply]
  · intro hpos
    have hne : u ≠ v := by
      rintro rfl
      linarith [hdiag u]
    exact ⟨hne, ⟨(u, v), hpos⟩, Or.inl ⟨rfl, rfl⟩⟩

private lemma inner_toEuclideanLin_eq_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = ⇑x ⬝ᵥ (M *ᵥ ⇑x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma normalized_quad_eq_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (x : EuclideanSpace ℝ V) :
    ⇑x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ ⇑x) =
      ∑ i : Fin (Fintype.card V),
        (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues finrank_euclideanSpace i *
          ⟪(WeightedGraphSignal.normalized_symmetric W hW).eigenvectorBasis
            finrank_euclideanSpace i, x⟫_ℝ ^ 2 := by
  let hS := WeightedGraphSignal.normalized_symmetric W hW
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  let eigs := hS.eigenvalues finrank_euclideanSpace
  have hx : x = ∑ i, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hTx : (WeightedGraphSignal.normalized W).toEuclideanLin x =
      ∑ i, (eigs i * ⟪b i, x⟫_ℝ) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hS.apply_eigenvectorBasis finrank_euclideanSpace i, smul_smul,
      RCLike.ofReal_real_eq_id, id_eq, mul_comm]
  rw [← inner_toEuclideanLin_eq_dotProduct, hTx, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm x (b i)]
  ring

private lemma signless_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (g : V → ℝ) :
    2 * ‖WeightedGraphSignal.scaled W g‖ ^ 2 -
      ⇑(WeightedGraphSignal.scaled W g) ⬝ᵥ
        (WeightedGraphSignal.normalized W *ᵥ ⇑(WeightedGraphSignal.scaled W g)) =
      (∑ u, ∑ v, W u v * (g u + g v) ^ 2) / 2 := by
  rw [WeightedGraphSignal.norm_scaled_sq W (fun v => (hd v).le) g,
    WeightedGraphSignal.scaled_quadratic W hd g,
    WeightedGraphSignal.quadratic_eq_edgeEnergy W hW g,
    WeightedGraphSignal.edgeEnergy]
  have hdeg_sum : 2 * ∑ v, WeightedGraphSignal.degree W v * g v ^ 2 =
      (∑ u, ∑ v, W u v * (2 * g u ^ 2 + 2 * g v ^ 2)) / 2 := by
    have h1 : ∑ u, ∑ v, W u v * (2 * g u ^ 2) =
        2 * ∑ u, WeightedGraphSignal.degree W u * g u ^ 2 := by
      simp_rw [WeightedGraphSignal.degree, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have h2 : ∑ u, ∑ v, W u v * (2 * g v ^ 2) =
        2 * ∑ v, WeightedGraphSignal.degree W v * g v ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [WeightedGraphSignal.degree, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [hW.apply u v]
      ring
    have h3 : ∑ u, ∑ v, W u v * (2 * g u ^ 2 + 2 * g v ^ 2) =
        (∑ u, ∑ v, W u v * (2 * g u ^ 2)) + ∑ u, ∑ v, W u v * (2 * g v ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h3, h1, h2]
    ring
  rw [hdeg_sum, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => by ring

private lemma eigenvalues_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hd : ∀ v, 0 < WeightedGraphSignal.degree W v) (i : Fin (Fintype.card V)) :
    0 ≤ (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues finrank_euclideanSpace i ∧
      (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues finrank_euclideanSpace i ≤ 2 := by
  let hS := WeightedGraphSignal.normalized_symmetric W hW
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  let x := b i
  let g : V → ℝ := fun v => x v / √(WeightedGraphSignal.degree W v)
  have hx : x = WeightedGraphSignal.scaled W g := by
    ext v
    simp only [WeightedGraphSignal.scaled, g]
    exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hd v)).ne').symm
  have hnorm : ‖x‖ = 1 := b.orthonormal.1 i
  have hquad : ⇑x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ ⇑x) =
      hS.eigenvalues finrank_euclideanSpace i := by
    rw [← inner_toEuclideanLin_eq_dotProduct,
      hS.apply_eigenvectorBasis finrank_euclideanSpace i,
      inner_smul_right, real_inner_self_eq_norm_sq, hnorm, RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hnonneg : 0 ≤ ⇑x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ ⇑x) := by
    rw [hx, WeightedGraphSignal.scaled_quadratic W hd g,
      WeightedGraphSignal.quadratic_eq_edgeEnergy W hW g, WeightedGraphSignal.edgeEnergy]
    exact div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hw u v) (sq_nonneg _)) zero_le_two
  have hle2 : 0 ≤ 2 * ‖x‖ ^ 2 - ⇑x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ ⇑x) := by
    rw [hx, signless_quadratic hW hd g]
    exact div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hw u v) (sq_nonneg _)) zero_le_two
  rw [hnorm, hquad] at hle2
  rw [hquad] at hnonneg
  exact ⟨hnonneg, by linarith⟩

private lemma mulVec_eq_zero_iff_const_on_edges {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hd : ∀ v, 0 < WeightedGraphSignal.degree W v) (x : V → ℝ) :
    WeightedGraphSignal.normalized W *ᵥ x = 0 ↔
      ∀ u v, 0 < W u v →
        x u / √(WeightedGraphSignal.degree W u) = x v / √(WeightedGraphSignal.degree W v) := by
  let g : V → ℝ := fun v => x v / √(WeightedGraphSignal.degree W v)
  let xe : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hxe : xe = WeightedGraphSignal.scaled W g := by
    ext v
    simp only [xe, WeightedGraphSignal.scaled, g]
    exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hd v)).ne').symm
  have hquad_eq : x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ x) =
      (∑ u, ∑ v, W u v * (g u - g v) ^ 2) / 2 := by
    have : x = ⇑(WeightedGraphSignal.scaled W g) := congrArg WithLp.ofLp hxe
    rw [this, WeightedGraphSignal.scaled_quadratic W hd g,
      WeightedGraphSignal.quadratic_eq_edgeEnergy W hW g, WeightedGraphSignal.edgeEnergy]
  constructor
  · intro hzero u v huv
    have hq0 : (∑ a, ∑ b, W a b * (g a - g b) ^ 2) / 2 = 0 := by
      rw [← hquad_eq, hzero, dotProduct_zero]
    have hsum0 : ∑ a, ∑ b, W a b * (g a - g b) ^ 2 = 0 := by linarith
    have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (hw a b) (sq_nonneg _))).mp hsum0 u
        (Finset.mem_univ u)
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      mul_nonneg (hw u b) (sq_nonneg _))).mp hu v (Finset.mem_univ v)
    have hsq0 : (g u - g v) ^ 2 = 0 := (mul_eq_zero.mp hv).resolve_left huv.ne'
    exact sub_eq_zero.mp ((sq_eq_zero_iff).mp hsq0)
  · intro hconst
    have hq0 : ⇑xe ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ ⇑xe) = 0 := by
      change x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ x) = 0
      rw [hquad_eq]
      have hsum0 : ∑ u, ∑ v, W u v * (g u - g v) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        rcases eq_or_lt_of_le (hw u v) with h0 | hpos
        · simp [← h0]
        · simp [g, hconst u v hpos]
      simp [hsum0]
    rw [normalized_quad_eq_expansion W hW xe] at hq0
    let hS := WeightedGraphSignal.normalized_symmetric W hW
    let b := hS.eigenvectorBasis finrank_euclideanSpace
    let eigs := hS.eigenvalues finrank_euclideanSpace
    have hterm0 : ∀ i, eigs i * ⟪b i, xe⟫_ℝ ^ 2 = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (eigenvalues_mem_Icc hW hw hd j).1 (sq_nonneg _))).mp hq0 i (Finset.mem_univ i)
    have hTx0 : (WeightedGraphSignal.normalized W).toEuclideanLin xe = 0 := by
      have hx_exp : xe = ∑ i, ⟪b i, xe⟫_ℝ • b i := (b.sum_repr' xe).symm
      conv_lhs => rw [hx_exp]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, hS.apply_eigenvectorBasis finrank_euclideanSpace i, smul_smul,
        RCLike.ofReal_real_eq_id, id_eq]
      have hmul : ⟪b i, xe⟫_ℝ * eigs i = 0 := by
        rcases mul_eq_zero.mp (hterm0 i) with h1 | h2
        · simp [h1]
        · simp [sq_eq_zero_iff.mp h2]
      change (⟪b i, xe⟫_ℝ * eigs i) • b i = 0
      rw [hmul, zero_smul]
    exact congrArg WithLp.ofLp hTx0

private lemma const_on_edges_iff_const_on_component {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hdiag : ∀ i, W i i = 0) (g : V → ℝ) :
    (∀ u v, 0 < W u v → g u = g v) ↔
      ∀ u v, (posWeightGraph W).connectedComponentMk u =
        (posWeightGraph W).connectedComponentMk v → g u = g v := by
  constructor
  · intro h u v hcomp
    have hreach : (posWeightGraph W).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact hcomp
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {a b : V}, (posWeightGraph W).Walk a b → g a = g b := by
      intro a b q
      induction q with
      | nil => rfl
      | cons hadj _ ih =>
        exact (h _ _ ((posWeightGraph_adj_iff hW hdiag).mp hadj)).trans ih
    exact hwalk p
  · intro h u v huv
    exact h u v (SimpleGraph.ConnectedComponent.sound
      ((posWeightGraph_adj_iff hW hdiag).mpr huv).reachable)

private lemma ker_finrank_eq_card_components {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v) :
    Module.finrank ℝ (WeightedGraphSignal.normalized W).mulVecLin.ker =
      Nat.card (posWeightGraph W).ConnectedComponent := by
  have : Finite (posWeightGraph W).ConnectedComponent :=
    Finite.of_surjective _ (fun c => ⟨c.out, c.out_eq⟩)
  have : Fintype (posWeightGraph W).ConnectedComponent := Fintype.ofFinite _
  let φ : ((posWeightGraph W).ConnectedComponent → ℝ) →ₗ[ℝ]
      (WeightedGraphSignal.normalized W).mulVecLin.ker :=
    { toFun := fun f =>
        ⟨fun v => √(WeightedGraphSignal.degree W v) *
            f ((posWeightGraph W).connectedComponentMk v), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
            mulVec_eq_zero_iff_const_on_edges hW hw hd]
          intro u v huv
          have hru : (posWeightGraph W).connectedComponentMk u =
              (posWeightGraph W).connectedComponentMk v :=
            SimpleGraph.ConnectedComponent.sound
              ((posWeightGraph_adj_iff hW hdiag).mpr huv).reachable
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hd u)).ne',
            mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hd v)).ne', hru]⟩
      map_add' := fun f₁ f₂ => by
        ext v; simp [mul_add]
      map_smul' := fun c f => by
        ext v; simp [mul_left_comm] }
  let ψ : (WeightedGraphSignal.normalized W).mulVecLin.ker →ₗ[ℝ]
      ((posWeightGraph W).ConnectedComponent → ℝ) :=
    { toFun := fun x c =>
        x.1 c.out / √(WeightedGraphSignal.degree W c.out)
      map_add' := fun x₁ x₂ => by
        ext c; simp [add_div]
      map_smul' := fun r x => by
        ext c; simp [mul_div_assoc] }
  have hleft : Function.LeftInverse ψ φ := by
    intro f
    ext c
    simp only [ψ, φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hd c.out)).ne']
    exact congrArg f c.out_eq
  have hright : Function.RightInverse ψ φ := by
    intro x
    ext v
    simp only [ψ, φ, LinearMap.coe_mk, AddHom.coe_mk]
    have hxker : WeightedGraphSignal.normalized W *ᵥ x.1 = 0 := x.2
    have hconst := (const_on_edges_iff_const_on_component hW hdiag
      (fun u => x.1 u / √(WeightedGraphSignal.degree W u))).mp
      ((mulVec_eq_zero_iff_const_on_edges hW hw hd x.1).mp hxker)
    have hcomp : (posWeightGraph W).connectedComponentMk
        ((posWeightGraph W).connectedComponentMk v).out =
        (posWeightGraph W).connectedComponentMk v :=
      ((posWeightGraph W).connectedComponentMk v).out_eq
    rw [hconst _ v hcomp, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hd v)).ne']
  let e : ((posWeightGraph W).ConnectedComponent → ℝ) ≃ₗ[ℝ]
      (WeightedGraphSignal.normalized W).mulVecLin.ker :=
    LinearEquiv.ofLinearMap φ ψ (LinearMap.ext hright) (LinearMap.ext hleft)
  rw [← e.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

private lemma ker_finrank_eq_eigenspace_zero {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) :
    Module.finrank ℝ (WeightedGraphSignal.normalized W).mulVecLin.ker =
      Module.finrank ℝ
        (Module.End.eigenspace (WeightedGraphSignal.normalized W).toEuclideanLin 0) := by
  let e : (WeightedGraphSignal.normalized W).mulVecLin.ker ≃ₗ[ℝ]
      Module.End.eigenspace (WeightedGraphSignal.normalized W).toEuclideanLin 0 :=
    { toFun := fun x => ⟨WithLp.toLp 2 x.1, by
        rw [Module.End.mem_eigenspace_iff, zero_smul]
        ext v
        exact congrFun x.2 v⟩
      invFun := fun y => ⟨⇑y.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hy := Module.End.mem_eigenspace_iff.mp y.2
        rw [zero_smul] at hy
        exact congrArg WithLp.ofLp hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

/-- Zero-eigenvalue multiplicity and bipartiteness of the normalized connectome Laplacian.

On a finite vertex type with at least two regions, for symmetric nonnegative weights with
zero diagonal and strictly positive nodal strengths, the kernel dimension of the symmetric
normalized Laplacian `𝓛 = D⁻¹ᐟ²(D - W)D⁻¹ᐟ²` equals the number of connected components of
the positive-weight connectome graph; the second-smallest eigenvalue is positive iff the
graph is connected, in which case `D¹ᐟ² 1 / ‖D¹ᐟ² 1‖` spans the kernel; and the largest
eigenvalue equals `2` iff some connected component is bipartite. Eigenvalues are indexed
in decreasing order, so the second-smallest is at index `N - 2` and the largest at `0`.

Source: F. R. K. Chung, *Spectral Graph Theory*, CBMS 92, AMS, 1997, Ch. 1, §1.2–1.4,
Lemma 1.7. <https://doi.org/10.1090/cbms/092> -/
theorem normalizedLaplacian_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ u v, 0 ≤ W u v)
    (hdiag : ∀ i, W i i = 0) (hd : ∀ v, 0 < WeightedGraphSignal.degree W v)
    (hN : 2 ≤ Fintype.card V) :
    Module.finrank ℝ (WeightedGraphSignal.normalized W).mulVecLin.ker =
        Nat.card (posWeightGraph W).ConnectedComponent
      ∧ (0 < (WeightedGraphSignal.normalized_symmetric W hW).eigenvalues
          finrank_euclideanSpace ⟨Fintype.card V - 2, by omega⟩ ↔
          (posWeightGraph W).Connected)
      ∧ ((posWeightGraph W).Connected →
          ∀ x : V → ℝ, (WeightedGraphSignal.normalized W) *ᵥ x = 0 ↔
            ∃ c : ℝ, x = c • (‖WeightedGraphSignal.scaled W 1‖⁻¹ •
              ⇑(WeightedGraphSignal.scaled W 1)))
      ∧ ((WeightedGraphSignal.normalized_symmetric W hW).eigenvalues
            finrank_euclideanSpace ⟨0, by omega⟩ = 2 ↔
          ∃ c : (posWeightGraph W).ConnectedComponent, IsBipartiteComponent W c) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hker_comp := ker_finrank_eq_card_components hW hw hdiag hd
  let hS := WeightedGraphSignal.normalized_symmetric W hW
  let eigs := hS.eigenvalues finrank_euclideanSpace
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  have hanti : Antitone eigs := hS.eigenvalues_antitone finrank_euclideanSpace
  have hcard_zero : (Finset.univ.filter fun i => eigs i = 0).card =
      Nat.card (posWeightGraph W).ConnectedComponent := by
    rw [← hker_comp, ker_finrank_eq_eigenspace_zero]
    exact hS.card_filter_eigenvalues_eq finrank_euclideanSpace 0
  have hconn_iff_card : (posWeightGraph W).Connected ↔
      Nat.card (posWeightGraph W).ConnectedComponent = 1 := by
    have : Finite (posWeightGraph W).ConnectedComponent :=
      Finite.of_surjective _ (fun c => ⟨c.out, c.out_eq⟩)
    constructor
    · intro hconn
      have : Subsingleton (posWeightGraph W).ConnectedComponent :=
        ⟨fun c₁ c₂ => by
          rw [← c₁.out_eq, ← c₂.out_eq]
          exact SimpleGraph.ConnectedComponent.sound (hconn c₁.out c₂.out)⟩
      exact Nat.card_unique
    · intro h1
      have : Subsingleton (posWeightGraph W).ConnectedComponent :=
        (Nat.card_eq_one_iff_unique.mp h1).1
      refine ⟨fun u v => ?_⟩
      exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  have hsecond : 0 < eigs ⟨Fintype.card V - 2, by omega⟩ ↔ (posWeightGraph W).Connected := by
    rw [hconn_iff_card, ← hcard_zero]
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    let prev : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
    have hcomp_pos : 0 < Nat.card (posWeightGraph W).ConnectedComponent :=
      Nat.card_pos
    have hlast0 : eigs last = 0 := by
      have hne : (Finset.univ.filter fun i => eigs i = 0).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      have hj0 : eigs j = 0 := (Finset.mem_filter.mp hj).2
      have hle : eigs last ≤ eigs j := hanti (by change j.val ≤ Fintype.card V - 1; omega)
      have hge : 0 ≤ eigs last := (eigenvalues_mem_Icc hW hw hd last).1
      linarith
    constructor
    · intro hpos
      have hfilt : Finset.univ.filter (fun i => eigs i = 0) = {last} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi0
          by_contra hne
          have hile : i ≤ prev := by
            change i.val ≤ Fintype.card V - 2
            have : i.val ≠ Fintype.card V - 1 := fun h => hne (Fin.ext h)
            omega
          have := hanti hile
          linarith
        · rintro rfl; exact hlast0
      rw [hfilt, Finset.card_singleton]
    · intro hcard1
      have hprev_ne : eigs prev ≠ 0 := by
        intro hprev0
        have hsub : ({prev, last} : Finset (Fin (Fintype.card V))) ⊆
            Finset.univ.filter (fun i => eigs i = 0) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hi with rfl | rfl
          · exact hprev0
          · exact hlast0
        have h2le : 2 ≤ (Finset.univ.filter fun i => eigs i = 0).card := by
          have hne_pl : prev ≠ last := by
            intro h; have := congrArg Fin.val h; dsimp [prev, last] at this; omega
          simpa [Finset.card_pair hne_pl] using Finset.card_le_card hsub
        omega
      exact lt_of_le_of_ne (eigenvalues_mem_Icc hW hw hd prev).1 hprev_ne.symm
  have hspan : (posWeightGraph W).Connected →
      ∀ x : V → ℝ, (WeightedGraphSignal.normalized W) *ᵥ x = 0 ↔
        ∃ c : ℝ, x = c • (‖WeightedGraphSignal.scaled W 1‖⁻¹ •
          ⇑(WeightedGraphSignal.scaled W 1)) := by
    intro hconn x
    have hnorm_pos : 0 < ‖WeightedGraphSignal.scaled W 1‖ := by
      rw [norm_pos_iff]
      intro h0
      have hv : (WeightedGraphSignal.scaled W 1) (Classical.arbitrary V) = 0 := by
        rw [h0]; rfl
      simp only [WeightedGraphSignal.scaled, Pi.one_apply, mul_one] at hv
      exact (Real.sqrt_pos.mpr (hd _)).ne' hv
    rw [mulVec_eq_zero_iff_const_on_edges hW hw hd,
      const_on_edges_iff_const_on_component hW hdiag]
    constructor
    · intro hconst
      let v₀ : V := Classical.arbitrary V
      let a : ℝ := x v₀ / √(WeightedGraphSignal.degree W v₀)
      refine ⟨a * ‖WeightedGraphSignal.scaled W 1‖, ?_⟩
      ext v
      have hcomp : (posWeightGraph W).connectedComponentMk v =
          (posWeightGraph W).connectedComponentMk v₀ :=
        SimpleGraph.ConnectedComponent.sound (hconn v v₀)
      have hv := hconst v v₀ hcomp
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_assoc a, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
      change x v = (x v₀ / √(WeightedGraphSignal.degree W v₀)) *
        (√(WeightedGraphSignal.degree W v) * 1)
      rw [mul_one, ← hv, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hd v)).ne']
    · rintro ⟨c, rfl⟩ u v _
      simp only [Pi.smul_apply, smul_eq_mul, WeightedGraphSignal.scaled, Pi.one_apply, mul_one]
      have hu := (Real.sqrt_pos.mpr (hd u)).ne'
      have hv := (Real.sqrt_pos.mpr (hd v)).ne'
      field_simp [hu, hv]
  have hbipartite : eigs ⟨0, by omega⟩ = 2 ↔
      ∃ c : (posWeightGraph W).ConnectedComponent, IsBipartiteComponent W c := by
    let top : Fin (Fintype.card V) := ⟨0, by omega⟩
    constructor
    · intro htop
      let x := b top
      let g : V → ℝ := fun v => x v / √(WeightedGraphSignal.degree W v)
      have hx : x = WeightedGraphSignal.scaled W g := by
        ext v
        simp only [WeightedGraphSignal.scaled, g]
        exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hd v)).ne').symm
      have hnorm : ‖x‖ = 1 := b.orthonormal.1 top
      have hquad : ⇑x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ ⇑x) = 2 := by
        rw [← inner_toEuclideanLin_eq_dotProduct,
          hS.apply_eigenvectorBasis finrank_euclideanSpace top,
          inner_smul_right, real_inner_self_eq_norm_sq, hnorm, RCLike.ofReal_real_eq_id, id_eq]
        change eigs top * 1 ^ 2 = 2
        rw [htop]
        ring
      have hsum0 : ∑ u, ∑ v, W u v * (g u + g v) ^ 2 = 0 := by
        have h := signless_quadratic hW hd g
        rw [← hx, hnorm, hquad] at h
        linarith
      have hanti_edge : ∀ u v, 0 < W u v → g u = -g v := by
        intro u v huv
        have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => mul_nonneg (hw a b) (sq_nonneg _))).mp hsum0 u
            (Finset.mem_univ u)
        have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          mul_nonneg (hw u b) (sq_nonneg _))).mp hu v (Finset.mem_univ v)
        have hsq0 : (g u + g v) ^ 2 = 0 := (mul_eq_zero.mp hv).resolve_left huv.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      have hg_ne : ∃ v₀ : V, g v₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hx0 : x = 0 := by
          ext v
          have := hall v
          simp only [g, div_eq_zero_iff, (Real.sqrt_pos.mpr (hd v)).ne', or_false] at this
          exact this
        rw [hx0, norm_zero] at hnorm
        norm_num at hnorm
      obtain ⟨v₀, hv₀⟩ := hg_ne
      let c := (posWeightGraph W).connectedComponentMk v₀
      let A : Set V := {v | (posWeightGraph W).connectedComponentMk v = c ∧ g v = g v₀}
      let B : Set V := {v | (posWeightGraph W).connectedComponentMk v = c ∧ g v = -g v₀}
      refine ⟨c, A, B, ⟨v₀, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
      · have hex : ∃ u₀ : V, 0 < W v₀ u₀ := by
          by_contra hall
          push Not at hall
          have hle : ∑ u, W v₀ u ≤ 0 := Finset.sum_nonpos fun u _ => hall u
          have hpos : 0 < ∑ u, W v₀ u := hd v₀
          linarith
        obtain ⟨u₀, hu₀⟩ := hex
        have hcomp : (posWeightGraph W).connectedComponentMk u₀ = c :=
          SimpleGraph.ConnectedComponent.sound
            (((posWeightGraph_adj_iff hW hdiag).mpr hu₀).symm.reachable)
        exact ⟨u₀, hcomp, by linarith [hanti_edge v₀ u₀ hu₀]⟩
      · rw [Set.disjoint_left]
        rintro v ⟨_, hA⟩ ⟨_, hB⟩
        exact hv₀ (by linarith)
      · intro v
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hcomp
          have hreach : (posWeightGraph W).Reachable v₀ v :=
            SimpleGraph.ConnectedComponent.exact hcomp.symm
          obtain ⟨p⟩ := hreach
          have hwalk_pm : ∀ {a b : V}, (posWeightGraph W).Walk a b →
              g b = g a ∨ g b = -g a := by
            intro a b q
            induction q with
            | nil => exact Or.inl rfl
            | cons hadj _ ih =>
              have hab := hanti_edge _ _ ((posWeightGraph_adj_iff hW hdiag).mp hadj)
              rcases ih with h | h
              · exact Or.inr (by linarith)
              · exact Or.inl (by linarith)
          rcases hwalk_pm p with h | h
          · exact Or.inl ⟨hcomp, h⟩
          · exact Or.inr ⟨hcomp, h⟩
      · intro u v huv
        have hcomp_uv : (posWeightGraph W).connectedComponentMk u =
            (posWeightGraph W).connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.sound
            ((posWeightGraph_adj_iff hW hdiag).mpr huv).reachable
        have hneg := hanti_edge u v huv
        exact ⟨fun ⟨hu, hg⟩ => ⟨hcomp_uv.symm.trans hu, by linarith⟩,
          fun ⟨hu, hg⟩ => ⟨hcomp_uv.symm.trans hu, by linarith⟩⟩
    · rintro ⟨c, A, B, ⟨v₀, hv₀⟩, _, hdisj, hcov, hedge⟩
      classical
      let g : V → ℝ := fun v => if v ∈ A then 1 else if v ∈ B then -1 else 0
      let x := WeightedGraphSignal.scaled W g
      have hx_ne : x ≠ 0 := by
        intro h0
        have hv : x v₀ = 0 := by rw [h0]; rfl
        simp only [x, WeightedGraphSignal.scaled, g, hv₀, ↓reduceIte, mul_one] at hv
        exact (Real.sqrt_pos.mpr (hd v₀)).ne' hv
      have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
      have hsign0 : ∑ u, ∑ v, W u v * (g u + g v) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        rcases eq_or_lt_of_le (hw u v) with h0 | huv
        · simp [← h0]
        · have hguv : g u + g v = 0 := by
            by_cases huA : u ∈ A
            · have hvB : v ∈ B := (hedge u v huv).1 huA
              have hvA : v ∉ A := Set.disjoint_right.mp hdisj hvB
              simp [g, huA, hvA, hvB]
            · by_cases huB : u ∈ B
              · have hvA : v ∈ A := (hedge u v huv).2 huB
                simp [g, huA, huB, hvA]
              · have hcomp_uv : (posWeightGraph W).connectedComponentMk u =
                    (posWeightGraph W).connectedComponentMk v :=
                  SimpleGraph.ConnectedComponent.sound
                    ((posWeightGraph_adj_iff hW hdiag).mpr huv).reachable
                have hvA : v ∉ A := fun h => by
                  have hvc : (posWeightGraph W).connectedComponentMk v = c :=
                    (hcov v).mp (Or.inl h)
                  exact ((hcov u).mpr (hcomp_uv.trans hvc)).elim huA huB
                have hvB : v ∉ B := fun h => by
                  have hvc : (posWeightGraph W).connectedComponentMk v = c :=
                    (hcov v).mp (Or.inr h)
                  exact ((hcov u).mpr (hcomp_uv.trans hvc)).elim huA huB
                simp [g, huA, huB, hvA, hvB]
          simp [hguv]
      have hquad2 : ⇑x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ ⇑x) = 2 * ‖x‖ ^ 2 := by
        have h := signless_quadratic hW hd g
        rw [hsign0] at h
        linarith
      have hle_top : ⇑x ⬝ᵥ (WeightedGraphSignal.normalized W *ᵥ ⇑x) ≤ eigs top * ‖x‖ ^ 2 := by
        rw [normalized_quad_eq_expansion W hW x]
        calc
          ∑ i, eigs i * ⟪b i, x⟫_ℝ ^ 2 ≤ ∑ i, eigs top * ⟪b i, x⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hanti (Fin.zero_le i)) (sq_nonneg _)
          _ = eigs top * ∑ i, ⟪b i, x⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = eigs top * ‖x‖ ^ 2 := by rw [OrthonormalBasis.sum_sq_inner_right]
      have h2le : 2 ≤ eigs top := by nlinarith
      have hle2 : eigs top ≤ 2 := (eigenvalues_mem_Icc hW hw hd top).2
      linarith
  exact ⟨hker_comp, hsecond, hspan, hbipartite⟩

end Connectome
