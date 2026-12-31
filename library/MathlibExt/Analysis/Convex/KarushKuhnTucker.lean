/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

open scoped Topology Pointwise

namespace MathlibExt.Analysis.Convex.KarushKuhnTucker

/-!
# Karush–Kuhn–Tucker conditions

A finite-dimensional Gordan alternative (strict linear solvability versus a
nontrivial nonnegative dependence), proved by strictly separating the negative
orthant from the range-plus-nonnegative-orthant sum, implies the
inequality-only KKT theorem: at a feasible local minimum satisfying LICQ on
the active constraints, a strict descent direction would contradict local
minimality along `t ↦ x + t • d`, so the alternative supplies nonnegative
multipliers with complementarity and stationarity.

Conversely, for convex problems the KKT conditions are sufficient:
`isMinOn_of_karush_kuhn_tucker_convex` shows that nonnegative multipliers with complementary
slackness and stationarity at `x` give `f x ≤ f y` for every feasible `y`, so a feasible `x` is a
global minimizer on the feasible set, with no constraint qualification (Boyd and Vandenberghe,
*Convex Optimization*, §5.5.3). Its ingredient is the first-order convexity inequality
`ConvexOn.add_fderiv_sub_le`.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `ι` be a finite type with decidable equality and `ℓ i` (`i : ι`) continuous linear
functionals on the real normed space `E`. If a linear functional `φ` on `ι → ℝ` vanishes at
`(ℓ i d)ᵢ` for every `d : E`, then its values `φ (Pi.single i 1)` on the standard basis are the
coefficients of a vanishing combination of the functionals `ℓ i`. -/
private lemma sum_smul_eq_zero_of_vanishing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : ι → E →L[ℝ] ℝ) (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ d, φ (fun i => ℓ i d) = 0) :
    ∑ i, φ (Pi.single i 1) • ℓ i = 0 := by
  ext d
  have hexpand := LinearMap.congr_fun
    ((Pi.basisFun ℝ ι).sum_dual_apply_smul_coord φ) (fun i => ℓ i d)
  simp only [Pi.basisFun_apply] at hexpand
  simpa [hφ d] using hexpand

/-- Gordan alternative for continuous linear functionals: either they are
jointly strictly negative somewhere, or some nontrivial nonnegative
combination vanishes. Proved by strictly separating the negative orthant
from the range-plus-nonneg-orthant sum. -/
private lemma gordan {ι : Type*} [Fintype ι] (ℓ : ι → E →L[ℝ] ℝ) :
    (∃ d : E, ∀ i, (ℓ i) d < 0) ∨
      ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ p ≠ 0 ∧ ∑ i, p i • ℓ i = 0 := by
  classical
  by_cases h : ∃ d : E, ∀ i, (ℓ i) d < 0
  · exact Or.inl h
  right
  let L : Submodule ℝ (ι → ℝ) := (LinearMap.pi fun i => (ℓ i).toLinearMap).range
  have hdisj : Disjoint (Set.univ.pi fun _ : ι => Set.Iio (0 : ℝ))
      ((L : Set (ι → ℝ)) + Set.Ici 0) := by
    rw [Set.disjoint_left]
    rintro _ hv ⟨_, ⟨d, rfl⟩, w, hw, rfl⟩
    exact h ⟨d, fun i => (le_add_of_nonneg_right (hw i)).trans_lt (hv i trivial)⟩
  obtain ⟨φ, u, hφu, huφ⟩ := geometric_hahn_banach_open (convex_pi fun _ _ => convex_Iio 0)
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio) (L.convex.add (convex_Ici 0)) hdisj
  have hu0 : u ≤ 0 := by simpa using huφ 0 ⟨0, L.zero_mem, 0, Set.self_mem_Ici, add_zero 0⟩
  -- The sum is a cone, so `φ` is nonnegative on it.
  have hcone : ∀ v ∈ L, ∀ w, 0 ≤ w → 0 ≤ φ (v + w) := fun v hv w hw => by
    by_contra! hneg
    have := huφ (((u - 1) / φ (v + w)) • (v + w)) ⟨_, L.smul_mem _ hv, _,
      smul_nonneg (div_nonneg_of_nonpos (by linarith) hneg.le) hw, (smul_add _ v w).symm⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
    linarith
  have hL : ∀ v ∈ L, φ v = 0 := fun v hv => le_antisymm
    (by simpa using hcone _ (L.neg_mem hv) 0 le_rfl) (by simpa using hcone v hv 0 le_rfl)
  refine ⟨fun i => φ (Pi.single i 1), fun i => ?_, fun hz => ?_,
    sum_smul_eq_zero_of_vanishing ℓ φ.toLinearMap fun d => hL _ ⟨d, rfl⟩⟩
  · simpa using hcone 0 L.zero_mem (Pi.single i 1) (Pi.single_nonneg.mpr zero_le_one)
  · have hφ0 : φ.toLinearMap = 0 :=
      (Pi.basisFun ℝ ι).ext fun i => by simpa using congrFun hz i
    exact ((hφu (fun _ => -1) (by simp)).trans_le hu0).ne (LinearMap.congr_fun hφ0 _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Let `V` be an additive commutative monoid and an `ℝ`-module, and `v : Fin m → V` a family.
Extending multipliers `c a ≥ 0` on the active constraints `{i // g i x = 0}` by zero to all
of `Fin m` gives multipliers `lam i ≥ 0` with complementary slackness `lam i * g i x = 0` and
`∑ i, lam i • v i = ∑ a, c a • v a`. -/
private lemma exists_extend_active {m : ℕ} {g : Fin m → E → ℝ} {x : E}
    (c : {i : Fin m // g i x = 0} → ℝ) (hc : ∀ a, 0 ≤ c a)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] (v : Fin m → V) :
    ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
      ∑ i, lam i • v i = ∑ a, c a • v a.val := by
  classical
  refine ⟨fun i => if h : g i x = 0 then c ⟨i, h⟩ else 0, fun i => ?_, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hc _
    · exact le_refl 0
  · dsimp only
    split_ifs with h
    · rw [h, mul_zero]
    · exact zero_mul _
  · have hact : ∀ a : {i // g i x = 0},
        (if h : g a x = 0 then c ⟨a, h⟩ else 0) • v a = c a • v a := fun a => by
      simp [a.property]
    have hinact : ∀ a : {i // ¬ g i x = 0},
        (if h : g a x = 0 then c ⟨a, h⟩ else 0) • v a = 0 := fun a => by
      simp [a.property]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => g i x = 0)]
    simp only [hact, hinact, Finset.sum_const_zero, add_zero]

/-- A real function `φ` with negative derivative `φ'` at `0` takes values below `φ 0` at all
sufficiently small `t > 0`. -/
private lemma eventually_lt_of_hasDerivAt_neg {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' 0)
    (hneg : φ' < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < φ 0 := by
  have hslope := (hφ.tendsto_slope.mono_left (nhdsWithin_mono 0
    (s := Set.Ioi 0) fun t ht => ne_of_gt ht)).eventually (eventually_lt_nhds hneg)
  filter_upwards [hslope, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, sub_zero, div_neg_iff] at ht
  rcases ht with ht | ht <;> linarith

/-- Let `f` and every `g i` be differentiable at `x`, with `g i x ≤ 0` for every `i`, and let `γ`
be a curve with `γ 0 = x` and derivative `d` at `0`. Suppose that for all sufficiently small
`t > 0` the point `γ t` lies in `S` as soon as `g i (γ t) ≤ 0` for every `i`. If the derivatives
at `x` of `f` and of every active constraint (`g i x = 0`) are negative at `d`, then `x` is not a
local minimum of `f` on `S`. -/
private lemma not_isLocalMinOn_of_descent {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {x d : E}
    {S : Set E} {γ : ℝ → E} (hf_diff : DifferentiableAt ℝ f x)
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x) (hfeas : ∀ i, g i x ≤ 0)
    (hγ0 : γ 0 = x) (hγ : HasDerivAt γ d 0)
    (hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, g i (γ t) ≤ 0) → γ t ∈ S)
    (hf : fderiv ℝ f x d < 0) (hg : ∀ i, g i x = 0 → fderiv ℝ (g i) x d < 0) :
    ¬ IsLocalMinOn f S x := fun hmin => by
  have hγx : Filter.Tendsto γ (𝓝[>] 0) (𝓝 x) :=
    (hγ0 ▸ hγ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hflt := eventually_lt_of_hasDerivAt_neg
    (hf_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm) hf
  have hgle : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, g i (γ t) ≤ 0 := by
    refine Filter.eventually_all.mpr fun i => ?_
    rcases (hfeas i).eq_or_lt with hi | hi
    · filter_upwards [eventually_lt_of_hasDerivAt_neg
        ((hg_diff i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm) (hg i hi)] with t ht
      simpa only [Function.comp_apply, hγ0, hi] using ht.le
    · exact (((hg_diff i).continuousAt.tendsto.comp hγx).eventually
        (eventually_lt_nhds hi)).mono fun t ht => ht.le
  have hγS := tendsto_nhdsWithin_iff.mpr ⟨hγx, hS.mp (hgle.mono fun t ht hSt => hSt ht)⟩
  obtain ⟨t, hle, hlt⟩ := ((hγS.eventually hmin).and hflt).exists
  simp only [Function.comp_apply, hγ0] at hlt
  exact hlt.not_ge hle

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Let `a`, `b i` (`i : Fin m`) and `c j` (`j : Fin p`) be vectors of a real vector space `V`
such that the `c j` and the active `b i` (those with `g i x = 0`) are jointly linearly
independent. If weights `q ≥ 0`, not all zero, on `a` and the active `b i` satisfy
`q none • a + ∑ i, q (some i) • b i = ∑ j, mu j • c j`, then there are multipliers `lam i ≥ 0`
with complementary slackness `lam i * g i x = 0`, and `nu j`, with
`a + ∑ i, lam i • b i + ∑ j, nu j • c j = 0`. -/
private lemma exists_multipliers {m p : ℕ} {g : Fin m → E → ℝ} {x : E}
    {V : Type*} [AddCommGroup V] [Module ℝ V] {a : V} {b : Fin m → V} {c : Fin p → V}
    (hindep : LinearIndependent ℝ (Sum.elim c fun i : {i : Fin m // g i x = 0} => b i.val))
    {q : Option {i : Fin m // g i x = 0} → ℝ} (hq : ∀ o, 0 ≤ q o) (hq_ne : q ≠ 0) {mu : Fin p → ℝ}
    (hsum : q none • a + ∑ i, q (some i) • b i.val = ∑ j, mu j • c j) :
    ∃ (lam : Fin m → ℝ) (nu : Fin p → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
      a + ∑ i, lam i • b i + ∑ j, nu j • c j = 0 := by
  -- Otherwise the relation would involve only the independent vectors.
  have hq0 : q none ≠ 0 := fun h0 => hq_ne <| by
    have hzero := Fintype.linearIndependent_iff.mp hindep (Sum.elim (-mu) fun i => q (some i))
      (by simp [← hsum, h0])
    funext o
    cases o with
    | none => exact h0
    | some i => exact hzero (.inr i)
  obtain ⟨lam, hlam_nonneg, hlam_slack, hlam_sum⟩ :=
    exists_extend_active (fun i => (q none)⁻¹ * q (some i))
      (fun i => mul_nonneg (inv_nonneg.mpr (hq _)) (hq _)) b
  refine ⟨lam, fun j => -((q none)⁻¹ * mu j), hlam_nonneg, hlam_slack, ?_⟩
  simp only [hlam_sum, mul_smul, neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, ← hsum,
    smul_add, inv_smul_smul₀ hq0]
  exact add_neg_cancel _

/--
**Karush–Kuhn–Tucker conditions for inequality constraints.** Let $E$ be a finite-dimensional
real normed space, let $f \colon E \to \mathbb{R}$ and $g_1, \dots, g_m \colon E \to \mathbb{R}$,
and let $x \in E$ be a point at which $f$ and every $g_i$ are differentiable; write $D$ for
the Fréchet derivative at $x$. Suppose that $x$ is feasible, that is $g_i(x) \le 0$ for every
$i$; that $x$ is a local minimizer of $f$ on the feasible set
$\{y \in E : g_i(y) \le 0 \text{ for every } i\}$; and that the derivatives $Dg_i(x)$ of the
active constraints, those $i$ with $g_i(x) = 0$, are linearly independent. Then there exist
multipliers $\lambda_1, \dots, \lambda_m \ge 0$ such that $\lambda_i g_i(x) = 0$ for every $i$
and $Df(x) + \sum_{i=1}^m \lambda_i Dg_i(x) = 0$.

Source: W. Karush, Minima of Functions of Several Variables with Inequalities
as Side Conditions (M.Sc. thesis, Univ. Chicago, 1939); H. W. Kuhn and
A. W. Tucker, Nonlinear Programming, Proc. Second Berkeley Symposium (1951),
481–492, DOI 10.1525/9780520411586-036.
-/
theorem karush_kuhn_tucker_inequality
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {x : E}
    [FiniteDimensional ℝ E]
    (hf_diff : DifferentiableAt ℝ f x)
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hfeas : ∀ i, g i x ≤ 0)
    (hmin : IsLocalMinOn f {y | ∀ i, g i y ≤ 0} x)
    (hLICQ : LinearIndependent ℝ
      (fun i : {i : Fin m // g i x = 0} => fderiv ℝ (g i.val) x)) :
    ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
      fderiv ℝ f x + ∑ i : Fin m, lam i • fderiv ℝ (g i) x = 0 := by
  rcases gordan fun o : Option {i : Fin m // g i x = 0} =>
      o.elim (fderiv ℝ f x) fun i => fderiv ℝ (g i.val) x with ⟨d, hd⟩ | ⟨q, hq, hq_ne, hsum⟩
  · -- A strict descent direction `d` contradicts local minimality along `t ↦ x + t • d`.
    have hγ : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    exact absurd hmin <| not_isLocalMinOn_of_descent hf_diff hg_diff hfeas (by simp) hγ
      (.of_forall fun _ => id) (hd none) fun i hi => hd (some ⟨i, hi⟩)
  · rw [Fintype.sum_option] at hsum
    -- There are no equality constraints here.
    obtain ⟨lam, nu, hlam_nonneg, hlam_slack, hstat⟩ := exists_multipliers
      (b := fun i => fderiv ℝ (g i) x) (c := Fin.elim0) (mu := 0)
      ((linearIndependent_equiv' (Equiv.emptySum (Fin 0) _)
        (funext fun | .inl j => j.elim0 | .inr _ => rfl)).mpr hLICQ)
      hq hq_ne (hsum.trans (Fin.sum_univ_zero _).symm)
    exact ⟨lam, hlam_nonneg, hlam_slack, by simpa using hstat⟩

end MathlibExt.Analysis.Convex.KarushKuhnTucker

/-- First-order condition for convexity: a convex function lies above its tangent line.
If `f` is convex on a convex set `s`, `x ∈ s`, `y ∈ s`, and `f` is differentiable at `x`,
then `f x + fderiv ℝ f x (y - x) ≤ f y`.
Source: S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §3.1.3, Eq. (3.2). -/
theorem ConvexOn.add_fderiv_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {x y : E}
    (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hf_diff : DifferentiableAt ℝ f x) :
    f x + fderiv ℝ f x (y - x) ≤ f y := by
  let g : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hg0 : g 0 = x := AffineMap.lineMap_apply_zero x y
  have hg1 : g 1 = y := AffineMap.lineMap_apply_one x y
  have hderiv : HasDerivAt (f ∘ g) (fderiv ℝ f x (y - x)) (0 : ℝ) :=
    hf_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 AffineMap.hasDerivAt_lineMap hg0.symm
  have hslope := (hf.comp_affineMap g).le_slope_of_hasDerivAt (x := 0) (y := 1)
    (by simpa [hg0] using hx) (by simpa [hg1] using hy) one_pos hderiv
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, hg0, hg1] at hslope
  linarith

namespace MathlibExt.Analysis.Convex.KarushKuhnTucker

/--
Convex KKT sufficiency, with the sign conventions of `karush_kuhn_tucker_inequality`
(minimize `f` subject to `g i y ≤ 0`). If `f` and every `g i` are convex on the whole space and
differentiable at `x`, and multipliers `lam` satisfy `lam i ≥ 0`, complementary slackness
`lam i * g i x = 0`, and stationarity `fderiv ℝ f x + ∑ i, lam i • fderiv ℝ (g i) x = 0`, then
`f x ≤ f y` for every feasible `y`. Feasibility of `x` itself is not needed for this bound;
when `x` is feasible, it is a global minimizer on the feasible set. No constraint qualification
is needed. An affine equality constraint `a y = 0`
can be encoded as the two convex constraints `a y ≤ 0` and `-a y ≤ 0`.
Source: S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §5.5.3.
-/
theorem isMinOn_of_karush_kuhn_tucker_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {x : E} {lam : Fin m → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hf_diff : DifferentiableAt ℝ f x) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hlam : ∀ i, 0 ≤ lam i) (hcs : ∀ i, lam i * g i x = 0)
    (hstat : fderiv ℝ f x + ∑ i : Fin m, lam i • fderiv ℝ (g i) x = 0) :
    IsMinOn f {y | ∀ i, g i y ≤ 0} x := by
  intro y hy
  have hf_le := hf_conv.add_fderiv_sub_le (Set.mem_univ x) (Set.mem_univ y) hf_diff
  have hstat_v := congrArg (fun L : E →L[ℝ] ℝ => L (y - x)) hstat
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at hstat_v
  have hsum_le : ∑ i : Fin m, lam i * fderiv ℝ (g i) x (y - x) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by
      have hg_le := (hg_conv i).add_fderiv_sub_le (Set.mem_univ x) (Set.mem_univ y) (hg_diff i)
      linarith [hcs i, mul_nonpos_of_nonneg_of_nonpos (hlam i) (hg_le.trans (hy i))]
  change f x ≤ f y
  linarith

end MathlibExt.Analysis.Convex.KarushKuhnTucker


/-! ### Mixed-constraint KKT under LICQ -/

namespace MathlibExt.Analysis.Convex.KarushKuhnTucker

/--
Mixed-constraint Karush–Kuhn–Tucker necessary conditions under LICQ.
Minimize `f` subject to finitely many inequality constraints `g i y ≤ 0` and equality
constraints `h j y = 0` on a finite-dimensional real normed space. If `x` is feasible, is a
local minimum of `f` on the feasible set, `f` and every `g i` are differentiable at `x`, every
`h j` is `C¹` at `x`, and the derivatives of all equality constraints together with the
derivatives of the active inequality constraints are linearly independent (LICQ), then there
are inequality multipliers `lam ≥ 0` with complementary slackness and free equality multipliers
`mu` such that `fderiv f x + ∑ i, lam i • fderiv (g i) x + ∑ j, mu j • fderiv (h j) x = 0`.

Source: J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
Chapter 12 (first-order necessary conditions under LICQ). Sign conventions: both statements
minimize `f`. The book writes inequality constraints as `cᵢ(y) ≥ 0` and its Lagrangian as
`f - ∑ λᵢ cᵢ`; taking `cᵢ = -g i` for the inequalities and `cⱼ = h j` for the equalities, its
multipliers are `lam i` on the inequalities and `-mu j` on the equalities. Regularity: the book
works in `ℝⁿ` and assumes `f` and every constraint continuously differentiable. Here `E` is any
finite-dimensional real normed space, `f` and the `g i` need only be differentiable at `x`, and
only the `h j` must be `C¹` near `x` (`ContDiffAt ℝ 1`), for the implicit-function step.
-/
theorem karush_kuhn_tucker_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m p : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ}
    {h : Fin p → E → ℝ} {x : E}
    (hf_diff : DifferentiableAt ℝ f x)
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh_diff : ∀ j, ContDiffAt ℝ 1 (h j) x)
    (hfeas : ∀ i, g i x ≤ 0)
    (heq : ∀ j, h j x = 0)
    (hmin : IsLocalMinOn f {y | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hLICQ : LinearIndependent ℝ
      (Sum.elim (fun j : Fin p => fderiv ℝ (h j) x)
        (fun i : {i : Fin m // g i x = 0} => fderiv ℝ (g i.val) x))) :
    ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
      fderiv ℝ f x + ∑ i : Fin m, lam i • fderiv ℝ (g i) x +
        ∑ j : Fin p, mu j • fderiv ℝ (h j) x = 0 := by
  let H : E →L[ℝ] (Fin p → ℝ) := ContinuousLinearMap.pi fun j => fderiv ℝ (h j) x
  let F : E → Fin p → ℝ := fun y j => h j y
  have hF : HasStrictFDerivAt F H x :=
    hasStrictFDerivAt_pi.mpr fun j => (hh_diff j).hasStrictFDerivAt_fderiv one_ne_zero
  -- `H` is surjective: a nonzero functional vanishing on its range would give a nontrivial
  -- relation among the independent equality derivatives.
  have hH : H.range = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hzero := Fintype.linearIndependent_iff.mp (hLICQ.comp _ Sum.inl_injective) _
      (sum_smul_eq_zero_of_vanishing (fun j => fderiv ℝ (h j) x) φ fun d => hφ ⟨d, rfl⟩)
    exact hφ_ne ((Pi.basisFun ℝ (Fin p)).ext fun j => by simpa using hzero j)
  let ℓ : Option {i : Fin m // g i x = 0} → E →L[ℝ] ℝ := fun o =>
    o.elim (fderiv ℝ f x) fun i => fderiv ℝ (g i.val) x
  -- Apply Gordan's alternative on the kernel of `H`.
  rcases gordan fun o => (ℓ o).comp H.ker.subtypeL with ⟨d, hd⟩ | ⟨q, hq, hq_ne, hsum⟩
  · -- By the implicit function theorem, a descent direction in the kernel is the velocity of a
    -- curve in the equality fiber.
    have hγ0 : hF.implicitFunction F H hH (F x) ((0 : ℝ) • d) = x := by simp
    have hsmul : HasDerivAt (fun t : ℝ => t • d) d 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const d
    have hγ := (hF.to_implicitFunction hH).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hsmul (zero_smul ℝ d).symm
    have hfiber : ∀ᶠ t in 𝓝 (0 : ℝ), F (hF.implicitFunction F H hH (F x) (t • d)) = F x :=
      (tendsto_const_nhds.prodMk_nhds (by simpa using hsmul.continuousAt.tendsto)).eventually
        (hF.map_implicitFunction_eq hH)
    exact absurd hmin <| not_isLocalMinOn_of_descent hf_diff hg_diff hfeas hγ0 hγ
      ((hfiber.filter_mono nhdsWithin_le_nhds).mono fun t ht hgt =>
        ⟨hgt, fun j => (congrFun ht j).trans (heq j)⟩)
      (hd none) fun i hi => hd (some ⟨i, hi⟩)
  · -- The combination vanishes on the kernel of `H`, so it is a combination of the equality
    -- derivatives.
    have hker : (⨅ j, LinearMap.ker (fderiv ℝ (h j) x).toLinearMap) ≤
        LinearMap.ker (∑ o, q o • ℓ o).toLinearMap := fun v hv => by
      have hvK : v ∈ H.ker := funext fun j => (Submodule.mem_iInf _).mp hv j
      simpa using congrArg (fun T : H.ker →L[ℝ] ℝ => T ⟨v, hvK⟩) hsum
    obtain ⟨mu, hmu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (mem_span_of_iInf_ker_le_ker hker)
    rw [Fintype.sum_option] at hmu
    exact exists_multipliers hLICQ hq hq_ne (mu := mu) <| by
      ext v
      simpa [ℓ] using (LinearMap.congr_fun hmu v).symm

end MathlibExt.Analysis.Convex.KarushKuhnTucker
