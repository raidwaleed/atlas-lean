/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section

namespace MathlibExt.Topology.Algebra.PeterWeylWanted

open MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate

section PWHelpers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Haar measure on the compact group `G`. -/
private abbrev pwHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    Measure G :=
  Measure.haar (G := G)

/-- Left translation on `L²(G, μ; ℂ)`: `(pwTransl g f) x = f (g⁻¹ * x)` a.e. -/
private noncomputable def pwTransl (g : G) :
    Lp ℂ 2 (pwHaar G) →ₗᵢ[ℂ] Lp ℂ 2 (pwHaar G) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => g⁻¹ * x)
    (measurePreserving_mul_left (pwHaar G) g⁻¹)

/-- On a compact Hausdorff topological group `G` with its Borel measurable structure, translation
by `g` is the domain action of `g⁻¹` on the complex `L²` space of Haar measure. -/
private theorem pwTransl_eq_smul (g : G) (f : Lp ℂ 2 (pwHaar G)) :
    pwTransl (G := G) g f = DomMulAct.mk g⁻¹ • f :=
  rfl

/-- Translation is multiplicative: `L (g * h) = L g ∘ L h`. -/
private theorem pwTransl_mul (g h : G) (f : Lp ℂ 2 (pwHaar G)) :
    pwTransl (G := G) (g * h) f = pwTransl (G := G) g (pwTransl (G := G) h f) := by
  rw [pwTransl_eq_smul, mul_inv_rev, DomMulAct.mk_mul]
  exact MulAction.toSemigroupAction.mul_smul _ _ f

/-- Translation by `1` is the identity. -/
private theorem pwTransl_one (f : Lp ℂ 2 (pwHaar G)) :
    pwTransl (G := G) 1 f = f := by
  rw [pwTransl_eq_smul, inv_one, DomMulAct.mk_one, one_smul]

/-- On a compact Hausdorff topological group `G` with its Borel measurable structure, the
translate by `g` of a fixed `f` in the complex `L²` space of Haar measure is continuous in `g`. -/
private theorem pwTransl_continuous (f : Lp ℂ 2 (pwHaar G)) :
    Continuous (fun g => pwTransl (G := G) g f) :=
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const

/-- Adjoint identity for translation. -/
private theorem pwTransl_inner (g : G) (u v : Lp ℂ 2 (pwHaar G)) :
    ⟪pwTransl (G := G) g u, v⟫ = ⟪u, pwTransl (G := G) g⁻¹ v⟫ := by
  have h : v = pwTransl (G := G) g (pwTransl (G := G) g⁻¹ v) := by
    rw [← pwTransl_mul, mul_inv_cancel, pwTransl_one]
  conv_lhs => rw [h]
  exact LinearIsometry.inner_map_map (pwTransl (G := G) g) u
    (pwTransl (G := G) g⁻¹ v)

/-- Mirrored adjoint identity for translation. -/
private theorem pwTransl_inner' (g : G) (u v : Lp ℂ 2 (pwHaar G)) :
    ⟪u, pwTransl (G := G) g v⟫ = ⟪pwTransl (G := G) g⁻¹ u, v⟫ := by
  rw [pwTransl_inner, inv_inv]

/-- Translation of `toLp F` is `toLp` of the translated continuous map. -/
private theorem pwTransl_toLp (F : C(G, ℂ)) (g : G) :
    pwTransl (G := G) g (ContinuousMap.toLp 2 (pwHaar G) ℂ F)
      = ContinuousMap.toLp 2 (pwHaar G) ℂ
        (F.comp ⟨fun t => g⁻¹ * t, continuous_const_mul g⁻¹⟩) :=
  rfl

/-- On a compact Hausdorff topological group `G` with its Borel measurable structure, `Φ` is the
continuous map sending `g` to the class of `h ↦ conj (k (h⁻¹ * g))` in the complex `L²` space of
Haar measure, for a continuous complex-valued kernel `k`. -/
private noncomputable def pwPhi (k : C(G, ℂ)) : C(G, Lp ℂ 2 (pwHaar G)) :=
  ⟨_, (ContinuousMap.toLp 2 (pwHaar G) ℂ).continuous.comp
    (ContinuousMap.curry ⟨fun p : G × G => conj (k (p.2⁻¹ * p.1)), by fun_prop⟩).continuous⟩

/-- On a compact Hausdorff topological group `G` with its Borel measurable structure, `T0` is the
continuous linear map sending `f` in the complex `L²` space of Haar measure to the continuous
function `g ↦ ⟪Φ g, f⟫`, for a continuous complex-valued kernel `k`. -/
private noncomputable def pwT0 (k : C(G, ℂ)) :
    (Lp ℂ 2 (pwHaar G)) →L[ℂ] C(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun g => ⟪pwPhi (G := G) k g, f⟫, by fun_prop⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => by simp [inner_add_right]
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => by simp [inner_smul_right] }
    ‖pwPhi (G := G) k‖ fun f => (ContinuousMap.norm_le _ (by positivity)).2 fun g =>
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le _ (norm_nonneg _)).1 le_rfl g)
          (norm_nonneg f))

/-- `T` is `toLp` after `T0`. -/
private noncomputable def pwT (k : C(G, ℂ)) :
    (Lp ℂ 2 (pwHaar G)) →L[ℂ] Lp ℂ 2 (pwHaar G) :=
  (ContinuousMap.toLp 2 (pwHaar G) ℂ).comp (pwT0 (G := G) k)

/-- Integral formula for `T0` applied to a continuous function `k'`, for a continuous kernel `k`
(both complex-valued) on a compact Hausdorff topological group `G` with its Borel measurable
structure. -/
private theorem pwT0_toLp_apply (k k' : C(G, ℂ)) (g : G) :
    pwT0 (G := G) k (ContinuousMap.toLp 2 (pwHaar G) ℂ k') g
      = ∫ h, k' h * k (h⁻¹ * g) ∂(pwHaar G) := by
  refine (MeasureTheory.ContinuousMap.inner_toLp (pwHaar G) _ k').trans ?_
  simp

/-- On a compact Hausdorff topological group `G` with its Borel measurable structure, `T` is a
compact operator for every continuous complex-valued kernel `k`, via Arzelà–Ascoli. -/
private theorem pwT_compact (k : C(G, ℂ)) :
    IsCompactOperator ⇑(pwT (G := G) k) := by
  refine IsCompactOperator.clm_comp (f := pwT0 (G := G) k) ?_ (ContinuousMap.toLp 2 (pwHaar G) ℂ)
  let e := ContinuousMap.isometryEquivBoundedOfCompact G ℂ
  suffices h : IsCompact (closure (e '' (pwT0 (G := G) k '' Metric.closedBall 0 1))) from
    (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
      ⟨_, Metric.closedBall_mem_nhds 0 one_pos, _, h.image e.symm.continuous,
        fun y hy => ⟨e y, subset_closure ⟨y, hy, rfl⟩, e.symm_apply_apply y⟩⟩
  refine BoundedContinuousFunction.arzela_ascoli _
    (isCompact_closedBall 0 ‖pwT0 (G := G) k‖) _ ?_ fun x₀ => ?_
  · rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 ((ContinuousMap.norm_le _ (norm_nonneg _)).1
      ((pwT0 (G := G) k).unit_le_opNorm f (mem_closedBall_zero_iff.1 hf)) x)
  · refine Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
    filter_upwards [(pwPhi (G := G) k).continuous.continuousAt.eventually
      (Metric.ball_mem_nhds _ hε)] with x hx
    rintro ⟨_, _, ⟨f, hf, rfl⟩, rfl⟩
    calc dist (pwT0 (G := G) k f x₀) (pwT0 (G := G) k f x)
        = ‖⟪pwPhi (G := G) k x₀ - pwPhi (G := G) k x, f⟫‖ := by
          rw [inner_sub_left, dist_eq_norm]
          rfl
      _ ≤ ‖pwPhi (G := G) k x₀ - pwPhi (G := G) k x‖ * 1 :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hf) (norm_nonneg _))
      _ < ε := by rwa [mul_one, ← dist_eq_norm, dist_comm]

/-- `T` commutes with every left translation. -/
private theorem pwT_comm (k : C(G, ℂ)) (a : G) (f : Lp ℂ 2 (pwHaar G)) :
    (pwT (G := G) k) (pwTransl (G := G) a f)
      = pwTransl (G := G) a ((pwT (G := G) k) f) := by
  refine congrArg (a₂ := (pwT0 (G := G) k f).comp ⟨fun t => a⁻¹ * t, continuous_const_mul a⁻¹⟩)
    (ContinuousMap.toLp 2 (pwHaar G) ℂ) (ContinuousMap.ext fun g => ?_)
  change ⟪pwPhi (G := G) k g, pwTransl (G := G) a f⟫ = ⟪pwPhi (G := G) k (a⁻¹ * g), f⟫
  rw [pwTransl_inner']
  refine congrArg (⟪·, f⟫) ((pwTransl_toLp (G := G) _ _).trans
    (congrArg (ContinuousMap.toLp 2 (pwHaar G) ℂ) (ContinuousMap.ext fun h => ?_)))
  simp [mul_assoc]

/-- `S` is `T† ∘L T`. -/
private noncomputable def pwS (k : C(G, ℂ)) :
    (Lp ℂ 2 (pwHaar G)) →L[ℂ] Lp ℂ 2 (pwHaar G) :=
  (ContinuousLinearMap.adjoint (pwT (G := G) k)).comp (pwT (G := G) k)

/-- `S` is compact. -/
private theorem pwS_compact (k : C(G, ℂ)) :
    IsCompactOperator ⇑(pwS (G := G) k) :=
  (pwT_compact (G := G) k).clm_comp (ContinuousLinearMap.adjoint (pwT (G := G) k))

/-- `S` is symmetric. -/
private theorem pwS_symmetric (k : C(G, ℂ)) :
    LinearMap.IsSymmetric ((pwS (G := G) k) :
      Lp ℂ 2 (pwHaar G) →ₗ[ℂ] Lp ℂ 2 (pwHaar G)) := fun _ _ =>
  (ContinuousLinearMap.adjoint_inner_left _ _ _).trans
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- The adjoint of `T` commutes with every translation. -/
private theorem pwAdj_comm (k : C(G, ℂ)) (a : G) (u : Lp ℂ 2 (pwHaar G)) :
    (ContinuousLinearMap.adjoint (pwT (G := G) k)) (pwTransl (G := G) a u)
      = pwTransl (G := G) a
        ((ContinuousLinearMap.adjoint (pwT (G := G) k)) u) := by
  refine ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, pwTransl_inner, ← pwT_comm, pwTransl_inner,
    ContinuousLinearMap.adjoint_inner_left]

/-- `S` commutes with every translation. -/
private theorem pwS_comm (k : C(G, ℂ)) (a : G) (f : Lp ℂ 2 (pwHaar G)) :
    (pwS (G := G) k) (pwTransl (G := G) a f)
      = pwTransl (G := G) a ((pwS (G := G) k) f) := by
  unfold pwS
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    pwT_comm, pwAdj_comm]

/-- Eigenspaces of `S` are invariant under every translation. -/
private theorem pwEigen_invariant (k : C(G, ℂ)) (c : ℂ) (a : G)
    (v : Lp ℂ 2 (pwHaar G))
    (hv : v ∈ Module.End.eigenspace ((pwS (G := G) k) :
      Module.End ℂ (Lp ℂ 2 (pwHaar G))) c) :
    pwTransl (G := G) a v ∈ Module.End.eigenspace ((pwS (G := G) k) :
      Module.End ℂ (Lp ℂ 2 (pwHaar G))) c := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hcomm : ((pwS (G := G) k) : Module.End ℂ (Lp ℂ 2 (pwHaar G)))
        (pwTransl (G := G) a v)
      = pwTransl (G := G) a (((pwS (G := G) k) :
        Module.End ℂ (Lp ℂ 2 (pwHaar G))) v) :=
    pwS_comm (G := G) k a v
  rw [hcomm, hv, map_smul]

/-- On a compact Hausdorff topological group `G` with its Borel measurable structure, let `k` be a
continuous complex-valued kernel with `∫ h, k h * k h⁻¹ ≠ 0` for Haar measure and
`k h * k (h⁻¹ * z⁻¹) = 0` for every `h`. Then some eigenvector of `S` with nonzero eigenvalue moves
under translation by `z`. -/
private theorem pwSeparation (z : G) (k : C(G, ℂ))
    (hi : ∫ h, k h * k (h⁻¹) ∂(pwHaar G) ≠ 0)
    (hii : ∀ h : G, k h * k (h⁻¹ * z⁻¹) = 0) :
    ∃ (c : ℂ) (_hc : c ≠ 0) (v : Lp ℂ 2 (pwHaar G)),
      v ∈ Module.End.eigenspace ((pwS (G := G) k) :
        Module.End ℂ (Lp ℂ 2 (pwHaar G))) c ∧ pwTransl (G := G) z v ≠ v := by
  by_contra! hall
  set ψ : Lp ℂ 2 (pwHaar G) := ContinuousMap.toLp 2 (pwHaar G) ℂ k
  have hS0 : (pwS (G := G) k) (pwTransl (G := G) z ψ - ψ) = 0 := by
    rw [← Submodule.mem_bot ℂ, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (pwS_compact (G := G) k) (pwS_symmetric (G := G) k), ← Submodule.iInf_orthogonal,
      Submodule.mem_iInf]
    intro c v hv
    refine (pwS_symmetric (G := G) k v _).symm.trans ?_
    rw [Module.End.mem_eigenspace_iff.1 hv, inner_smul_left]
    obtain rfl | hc := eq_or_ne c 0
    · simp
    · have h := (pwTransl (G := G) z).inner_map_map v ψ
      rw [hall c hc v hv] at h
      rw [inner_sub_right, h, sub_self, mul_zero]
  have hT0 : (pwT (G := G) k) (pwTransl (G := G) z ψ - ψ) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left]
    exact (congrArg (⟪·, _⟫) hS0).trans (inner_zero_left _)
  rw [map_sub, sub_eq_zero, pwT_comm] at hT0
  have h1 : pwT0 (G := G) k ψ (z⁻¹ * 1) = pwT0 (G := G) k ψ 1 :=
    DFunLike.congr_fun ((ContinuousMap.toLp_inj (pwHaar G)).mp
      ((pwTransl_toLp (G := G) (pwT0 (G := G) k ψ) z).symm.trans hT0)) 1
  rw [pwT0_toLp_apply, pwT0_toLp_apply] at h1
  simp only [mul_one, hii, integral_zero] at h1
  exact hi h1.symm

/-- Bump kernel separating `z ≠ 1` from `1`. -/
private theorem pwBump {z : G} (hz : z ≠ 1) :
    ∃ k : C(G, ℂ), (∫ h, k h * k (h⁻¹) ∂(pwHaar G)) ≠ 0 ∧
      ∀ h : G, k h * k (h⁻¹ * z⁻¹) = 0 := by
  obtain ⟨V, hVopen, h1V, hVV⟩ := exists_open_nhds_one_mul_subset
    (isOpen_compl_singleton.mem_nhds (inv_ne_one.mpr hz).symm)
  obtain ⟨f, hf0, hf1, hfb⟩ := exists_continuous_zero_one_of_isClosed hVopen.isClosed_compl
    isClosed_singleton (Set.disjoint_singleton_right.2 fun h : (1 : G) ∈ Vᶜ => h h1V)
  refine ⟨⟨fun x => ((f x : ℝ) : ℂ), by fun_prop⟩, ?_, fun h => ?_⟩
  · have hpos : 0 < ∫ h, f h * f h⁻¹ ∂(pwHaar G) :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1) (by fun_prop)
        (.of_compactSpace _) (fun h => mul_nonneg (hfb h).1 (hfb h⁻¹).1) (by simp [hf1 rfl])
    simpa [← Complex.ofReal_mul, integral_complex_ofReal] using hpos.ne'
  · by_contra hne
    simp only [ContinuousMap.coe_mk, mul_eq_zero, Complex.ofReal_eq_zero, not_or] at hne
    exact hVV (Set.mul_mem_mul (not_not.1 (mt (@hf0 h) hne.1)) (not_not.1 (mt (@hf0 _) hne.2)))
      (mul_inv_cancel_left h z⁻¹)

/-- On a compact Hausdorff topological group `G` with its Borel measurable structure, let `E` be a
finite-dimensional subspace of the complex `L²` space of Haar measure that every translation maps
into itself, and let `v₀m ∈ E` move under translation by `z`. Then for some `n > 0` there is a
continuous map `ρ` from `G` to the unitary `n × n` complex matrices that preserves `1` and products
and has `ρ z ≠ 1`. -/
private theorem pwRep (E : Submodule ℂ (Lp ℂ 2 (pwHaar G)))
    (hfin : FiniteDimensional ℂ ↥E)
    (hinv : ∀ (g : G) (v : Lp ℂ 2 (pwHaar G)),
      v ∈ E → pwTransl (G := G) g v ∈ E)
    (z : G) (v₀m : ↥E)
    (hne0 : pwTransl (G := G) z (v₀m : Lp ℂ 2 (pwHaar G))
      ≠ (v₀m : Lp ℂ 2 (pwHaar G))) :
    ∃ (n : ℕ) (_hn : 0 < n) (ρ : G → Matrix (Fin n) (Fin n) ℂ),
      Continuous ρ ∧ ρ 1 = 1 ∧ (∀ g h : G, ρ (g * h) = ρ g * ρ h) ∧
      (∀ g : G, ρ g ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ ρ z ≠ 1 := by
  let U : G →* Module.End ℂ ↥E :=
    { toFun := fun g => (pwTransl (G := G) g).toLinearMap.restrict (hinv g)
      map_one' := LinearMap.ext fun x => Subtype.ext (pwTransl_one (x : Lp ℂ 2 (pwHaar G)))
      map_mul' := fun g h =>
        LinearMap.ext fun x => Subtype.ext (pwTransl_mul g h (x : Lp ℂ 2 (pwHaar G))) }
  have hU : ∀ g, U g ∈ unitary (Module.End ℂ ↥E) := fun g => by
    have hstar : star (U g) = U g⁻¹ := ((LinearMap.eq_adjoint_iff (U g⁻¹) (U g)).2 fun x y =>
      (pwTransl_inner' (G := G) g (x : Lp ℂ 2 (pwHaar G)) y).symm).symm
    simp [Unitary.mem_iff, hstar, ← map_mul]
  let b := stdOrthonormalBasis ℂ ↥E
  let M := LinearMap.toMatrixOrthonormal b
  have hv0 : v₀m ≠ 0 := by
    rintro rfl
    exact hne0 (map_zero _)
  refine ⟨_, Module.finrank_pos_iff.2 ⟨v₀m, 0, hv0⟩, fun g => M (U g),
    continuous_matrix fun i j => ?_, by simp, fun g h => by simp,
    fun g => Unitary.map_mem M (hU g), fun h => hne0 ?_⟩
  · refine ((continuous_const (y := (b i : Lp ℂ 2 (pwHaar G)))).inner
      (pwTransl_continuous (G := G) (b j : Lp ℂ 2 (pwHaar G)))).congr fun g => ?_
    exact ((LinearMap.toMatrix_apply ..).trans (b.repr_apply_apply ..)).symm
  · exact congrArg Subtype.val (LinearMap.congr_fun ((map_eq_one_iff M M.injective).1 h) v₀m)

end PWHelpers

/--
**Peter–Weyl theorem: unitary representations separate points.** Let $G$ be a compact Hausdorff
topological group and let $x \ne y$ be elements of $G$. Then there are an integer $n > 0$ and a
continuous map $\rho$ from $G$ to the complex $n \times n$ matrices such that $\rho(1) = 1$,
$\rho(gh) = \rho(g)\rho(h)$ for all $g, h \in G$, the matrix $\rho(g)$ is unitary for every
$g \in G$, and $\rho(x) \ne \rho(y)$.

Proves `Wanted` entry `peter_weyl_point_separation`.

Source: F. Peter and H. Weyl, Math. Ann. 97 (1927), 737–755; Folland, A Course in
Abstract Harmonic Analysis 2nd ed.; Knapp, Lie Groups Beyond an Introduction 2nd ed.
-/
public theorem peter_weyl_point_separation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    {x y : G} (hxy : x ≠ y) :
    ∃ (n : ℕ) (_hn : 0 < n) (ρ : G → Matrix (Fin n) (Fin n) ℂ),
      Continuous ρ ∧
      ρ 1 = 1 ∧
      (∀ g h : G, ρ (g * h) = ρ g * ρ h) ∧
      (∀ g : G, ρ g ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      ρ x ≠ ρ y := by
  borelize G
  have hz : x⁻¹ * y ≠ 1 := by
    intro h
    exact hxy (inv_mul_eq_one.mp h)
  obtain ⟨k, hi, hii⟩ := pwBump (G := G) hz
  obtain ⟨c, hc, v₀, hmem, hne⟩ := pwSeparation (G := G) (x⁻¹ * y) k hi hii
  set E : Submodule ℂ (Lp ℂ 2 (pwHaar G)) :=
    Module.End.eigenspace ((pwS (G := G) k) :
      Module.End ℂ (Lp ℂ 2 (pwHaar G))) c with hEdef
  have hfin : FiniteDimensional ℂ ↥E :=
    ContinuousLinearMap.finite_dimensional_eigenspace (pwS_compact (G := G) k) c hc
  have hinv : ∀ (g : G) (v : Lp ℂ 2 (pwHaar G)),
      v ∈ E → pwTransl (G := G) g v ∈ E := by
    intro g v hv
    exact pwEigen_invariant (G := G) k c g v hv
  obtain ⟨n, hn, ρ, hρc, hρ1, hρm, hρu, hρz⟩ :=
    pwRep (G := G) E hfin hinv (x⁻¹ * y) ⟨v₀, hmem⟩ hne
  refine ⟨n, hn, ρ, hρc, hρ1, hρm, hρu, ?_⟩
  intro hxy'
  apply hρz
  rw [hρm x⁻¹ y, ← hxy', ← hρm, inv_mul_cancel, hρ1]

end MathlibExt.Topology.Algebra.PeterWeylWanted
