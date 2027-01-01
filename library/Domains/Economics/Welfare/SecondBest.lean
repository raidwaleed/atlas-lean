/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import MathlibExt.Probability.Diffusion.KolmogorovEquations
import MathlibExt.Geometry.Manifold.MFDeriv.LagrangeMultipliers
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Lipsey–Lancaster theory of second best

The first marginal ratio is constrained to be `k` times the corresponding resource ratio.
The remaining first-best conditions need not hold at a constrained optimum. Even their
number is not a welfare ranking.

The coordinates of `grad` are the partial derivatives `pderiv`. We index from zero, so
coordinate `0` is the distorted one and coordinate `n - 1` is the numeraire.

Source: Lipsey and Lancaster (1956), The general theory of second best, Review of Economic
Studies: [doi:10.2307/2296233](https://doi.org/10.2307/2296233) (not read; unverified).
-/

@[expose] public noncomputable section

open MathlibExt.Probability.FokkerPlanck Filter Topology
open scoped Manifold

namespace Economics.SecondBest

variable {n : ℕ}

/-- The first coordinate in an economy with at least three goods. -/
abbrev firstGood (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩

/-- The last coordinate, used as the numeraire. -/
abbrev numeraire (hn : 3 ≤ n) : Fin n := ⟨n - 1, by omega⟩

/-- The common domain of the marginal ratios: both numeraire derivatives are nonzero. -/
def ratioDomain (hn : 3 ≤ n) (F Φ : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | grad F x (numeraire hn) ≠ 0 ∧ grad Φ x (numeraire hn) ≠ 0}

/-- The distortion `Q`. Only its restriction to `ratioDomain hn F Φ` is used as a constraint. -/
def distortion (hn : 3 ≤ n) (F Φ : (Fin n → ℝ) → ℝ) (k : ℝ) (x : Fin n → ℝ) : ℝ :=
  grad F x (firstGood hn) / grad F x (numeraire hn) -
    k * (grad Φ x (firstGood hn) / grad Φ x (numeraire hn))

/-- Feasible allocations satisfy both equalities and lie in the domain of `Q`. -/
def feasible (hn : 3 ≤ n) (F Φ : (Fin n → ℝ) → ℝ) (k : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ ratioDomain hn F Φ ∧ Φ x = 0 ∧ distortion hn F Φ k x = 0}

open scoped Classical in
/-- The remaining goods for which the Paretian marginal condition holds at an allocation
in the domain of the ratios. The first and last coordinates are excluded. -/
def satisfied (hn : 3 ≤ n) (F Φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < i.val ∧ i.val + 1 < n ∧
    grad F x i / grad F x (numeraire hn) = grad Φ x i / grad Φ x (numeraire hn)

/-- **More Paretian conditions can mean lower welfare.** There are twice continuously
differentiable functions of three goods and `k ≠ 1` with two feasible allocations.
At both, the first resource derivative is nonzero and the two constraint gradients are
independent. The first allocation is a local constrained maximizer, but the second satisfies
strictly more of the remaining marginal conditions and has strictly lower welfare. -/
theorem more_conditions_lower_welfare :
    ∃ (F Φ : (Fin 3 → ℝ) → ℝ) (k : ℝ) (x y : Fin 3 → ℝ),
      ContDiff ℝ 2 F ∧ ContDiff ℝ 2 Φ ∧ k ≠ 1 ∧
      (∀ z ∈ ({x, y} : Set (Fin 3 → ℝ)), z ∈ feasible le_rfl F Φ k ∧ grad Φ z 0 ≠ 0 ∧
        LinearIndependent ℝ ![grad Φ z, grad (distortion le_rfl F Φ k) z]) ∧
      IsLocalMaxOn F (feasible le_rfl F Φ k) x ∧
      (satisfied le_rfl F Φ x).card < (satisfied le_rfl F Φ y).card ∧ F y < F x := by
  let F (z : Fin 3 → ℝ) := z 2 + 3 * z 0 - (z 0 - z 1) * (z 0 - z 1) - z 1 * z 1
  let Φ (z : Fin 3 → ℝ) := z 0 + z 2
  let w (t : ℝ) : Fin 3 → ℝ := ![t, t, -t]
  have hΦ (z : Fin 3 → ℝ) : grad Φ z = ![1, 0, 1] := by
    funext i
    change pderiv i (fun z : Fin 3 → ℝ => z 0 + z 2) z = _
    rw [pderiv_add (by fun_prop) (by fun_prop)]
    simp only [pderiv, (hasFDerivAt_apply (𝕜 := ℝ) _ z).fderiv, ContinuousLinearMap.proj_apply]
    fin_cases i <;> norm_num [Pi.single_apply]
  have hF (z : Fin 3 → ℝ) : grad F z = ![3 - 2 * (z 0 - z 1), 2 * (z 0 - z 1) - 2 * z 1, 1] := by
    funext i
    change pderiv i F z = _
    unfold F
    rw [pderiv_sub (by fun_prop) (by fun_prop), pderiv_sub (by fun_prop) (by fun_prop),
      pderiv_add (by fun_prop) (by fun_prop), pderiv_const_mul (by fun_prop),
      pderiv_mul (by fun_prop) (by fun_prop), pderiv_mul (by fun_prop) (by fun_prop),
      pderiv_sub (by fun_prop) (by fun_prop)]
    simp only [pderiv, (hasFDerivAt_apply (𝕜 := ℝ) _ z).fderiv, ContinuousLinearMap.proj_apply]
    fin_cases i <;> norm_num [Pi.single_apply] <;> ring
  have hQ : distortion le_rfl F Φ 3 = fun z => -2 * (z 0 - z 1) := by
    funext z
    norm_num [distortion, hF, hΦ, firstGood, numeraire]
  have hgrad (z) : grad (distortion le_rfl F Φ 3) z = ![-2, 2, 0] := by
    rw [hQ]
    funext i
    change pderiv i _ z = _
    rw [pderiv_const_mul (by fun_prop), pderiv_sub (by fun_prop) (by fun_prop)]
    simp only [pderiv, (hasFDerivAt_apply (𝕜 := ℝ) _ z).fderiv, ContinuousLinearMap.proj_apply]
    fin_cases i <;> norm_num [Pi.single_apply]
  have hfeas (t : ℝ) : w t ∈ feasible le_rfl F Φ 3 := by
    change w t ∈ ratioDomain le_rfl F Φ ∧ Φ (w t) = 0 ∧ distortion le_rfl F Φ 3 (w t) = 0
    rw [hQ]
    norm_num [ratioDomain, hF, hΦ, numeraire, Φ, w]
  refine ⟨F, Φ, 3, w 1, w 0, by unfold F; fun_prop, by unfold Φ; fun_prop, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hΦ, hgrad]
    refine ⟨?_, by norm_num, linearIndependent_fin2.mpr ⟨?_, ?_⟩⟩
    · rcases hz with rfl | hz
      · exact hfeas 1
      · exact (Set.mem_singleton_iff.mp hz).symm ▸ hfeas 0
    · intro he
      have := congrFun he 0
      norm_num at this
    · intro a he
      have := congrFun he 2
      norm_num at this
  · apply IsMaxOn.isLocalMaxOn
    apply isMaxOn_iff.mpr
    rintro z ⟨_, hz, hq⟩
    rw [hQ] at hq
    change z 0 + z 2 = 0 at hz
    have he : z 0 = z 1 := by linarith
    change F z ≤ F (w 1)
    norm_num [F, w, he]
    nlinarith [sq_nonneg (z 1 - 1)]
  · norm_num [satisfied, hF, hΦ, numeraire, w,
      show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide, Finset.filter_insert,
      Finset.filter_singleton]
  · norm_num [F, w]

variable (hn : 3 ≤ n) (F Φ : (Fin n → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (hΦ : ContDiff ℝ 2 Φ)

include hF hΦ in
/-- **First-best condition.** At a local maximizer of twice continuously differentiable
`F` on `Φ = 0` in dimension at least three, with `Φ` twice continuously differentiable
and both numeraire partial derivatives nonzero, all the other marginal ratios agree.
This is the single-constraint rule `IsLocalExtrOn.exists_eq_smul_mfderiv` in coordinates. -/
theorem first_best (x : Fin n → ℝ) (hx : x ∈ ratioDomain hn F Φ)
    (hzero : Φ x = 0) (hmax : IsLocalMaxOn F {z | Φ z = 0} x)
    (i : Fin n) (_hi : i.val + 1 < n) :
    grad F x i / grad F x (numeraire hn) = grad Φ x i / grad Φ x (numeraire hn) := by
  have he : IsLocalExtrOn F {z | Φ z = Φ x} x := by rw [hzero]; exact Or.inr hmax
  have hne : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) Φ x ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    exact fun e => hx.2 (DFunLike.congr_fun e (Pi.single (numeraire hn) 1))
  obtain ⟨μ, hμ⟩ := he.exists_eq_smul_mfderiv BoundarylessManifold.isInteriorPoint
    (contMDiffAt_iff_contDiffAt.mpr ((hF.of_le (by norm_num)).contDiffAt))
    (contMDiffAt_iff_contDiffAt.mpr ((hΦ.of_le (by norm_num)).contDiffAt)) hne
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hμ
  have h (j : Fin n) : grad F x j = μ * grad Φ x j :=
    DFunLike.congr_fun hμ (Pi.single j 1)
  rw [div_eq_div_iff hx.1 hx.2, h i, h (numeraire hn)]
  ring

include hF hΦ in
/-- **Nonzero second-best multiplier.** Let `n ≥ 3`, `F, Φ` be `C²`, and `k ≠ 1`.
At a feasible local maximizer with nonzero first resource derivative and independent
constraint gradients, the objective gradient is a linear combination of the two gradients
with nonzero coefficient of the distortion. Feasibility requires both denominators to be
nonzero. The multiplier rule is `IsLocalExtrOn.exists_eq_sum_smul_mfderiv_of_linearIndependent`. -/
theorem multipliers (k : ℝ) (hk : k ≠ 1) (x : Fin n → ℝ) (hx : x ∈ feasible hn F Φ k)
    (hmax : IsLocalMaxOn F (feasible hn F Φ k) x) (h₁ : grad Φ x (firstGood hn) ≠ 0)
    (hind : LinearIndependent ℝ ![grad Φ x, grad (distortion hn F Φ k) x]) :
    ∃ μ θ : ℝ, θ ≠ 0 ∧ grad F x = μ • grad Φ x + θ • grad (distortion hn F Φ k) x := by
  let Q := distortion hn F Φ k
  let c : Fin 2 → (Fin n → ℝ) → ℝ := ![Φ, Q]
  have hpartial {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ 2 G) (i : Fin n) :
      ContDiff ℝ 1 (fun z => grad G z i) := contDiff_pderiv (k := 1) hG i
  have hQ : ContDiffAt ℝ 1 Q x :=
    ((hpartial hF _).contDiffAt.div (hpartial hF _).contDiffAt hx.1.1).sub
      (contDiffAt_const.mul ((hpartial hΦ _).contDiffAt.div (hpartial hΦ _).contDiffAt hx.1.2))
  have hdom : ∀ᶠ z in 𝓝 x, z ∈ ratioDomain hn F Φ :=
    ((hpartial hF _).continuous.continuousAt.eventually_ne hx.1.1).and
      ((hpartial hΦ _).continuous.continuousAt.eventually_ne hx.1.2)
  have he : IsLocalExtrOn F {z | ∀ i, c i z = c i x} x := by
    right
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp hmax, hdom] with z hz hzd
    intro h
    exact hz ⟨hzd, (h 0).trans hx.2.1, (h 1).trans hx.2.2⟩
  let E := Fin n → ℝ
  let L : (E →L[ℝ] ℝ) →ₗ[ℝ] E := LinearMap.pi fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : E)).toLinearMap
  have hi : LinearIndependent ℝ (M := E →L[ℝ] ℝ)
      (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (c i) x) := by
    apply LinearIndependent.of_comp L
    have hcoord : L ∘ (fun i => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (c i) x : E →L[ℝ] ℝ)) =
        ![grad Φ x, grad Q x] := by
      funext i
      simp only [mfderiv_eq_fderiv]
      fin_cases i <;> rfl
    rw [hcoord]
    exact hind
  have hc (i : Fin 2) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (c i) x := by
    rw [contMDiffAt_iff_contDiffAt]
    fin_cases i
    · exact (hΦ.of_le (by norm_num)).contDiffAt
    · exact hQ
  obtain ⟨a, ha⟩ := he.exists_eq_sum_smul_mfderiv_of_linearIndependent
    BoundarylessManifold.isInteriorPoint (contMDiffAt_iff_contDiffAt.mpr
      (hF.of_le (by norm_num)).contDiffAt) hc hi
  simp only [mfderiv_eq_fderiv] at ha
  change fderiv ℝ F x = ∑ i : Fin 2, a i • fderiv ℝ (c i) x at ha
  rw [Fin.sum_univ_two] at ha
  have hgrad : grad F x = a 0 • grad Φ x + a 1 • grad Q x :=
    funext fun i => DFunLike.congr_fun ha (Pi.single i 1)
  refine ⟨a 0, a 1, ?_, hgrad⟩
  intro hz
  rw [hz, zero_smul, add_zero] at hgrad
  have hr : grad F x (firstGood hn) / grad F x (numeraire hn) =
      grad Φ x (firstGood hn) / grad Φ x (numeraire hn) := by
    rw [div_eq_div_iff hx.1.1 hx.1.2, hgrad, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  apply hk
  exact mul_right_cancel₀ (div_ne_zero h₁ hx.1.2)
    ((sub_eq_zero.mp hx.2.2).symm.trans (hr.trans (one_mul _).symm))

include hF hΦ in
/-- **Remaining marginal conditions.** Under the second-best hypotheses, take any
multipliers `μ, θ` representing the objective gradient at the feasible local maximum.
For each good other than the first and the numeraire, its Paretian ratio holds if and only
if the numeraire terms do not cancel and the distortion and resource cross-products agree.
The two `C²` functions, `k ≠ 1`, nonzero numeraire derivatives, nonzero first resource
partial and independence of the two constraint gradients are as in `multipliers`. -/
theorem paretian_iff (k : ℝ) (hk : k ≠ 1) (x : Fin n → ℝ) (hx : x ∈ feasible hn F Φ k)
    (hmax : IsLocalMaxOn F (feasible hn F Φ k) x) (h₁ : grad Φ x (firstGood hn) ≠ 0)
    (hind : LinearIndependent ℝ ![grad Φ x, grad (distortion hn F Φ k) x])
    (μ θ : ℝ) (he : grad F x = μ • grad Φ x + θ • grad (distortion hn F Φ k) x)
    (i : Fin n) (_hfirst : 0 < i.val) (_hlast : i.val + 1 < n) :
    let j := numeraire hn
    let Q := distortion hn F Φ k
    grad F x i / grad F x j = grad Φ x i / grad Φ x j ↔
      μ * grad Φ x j ≠ -θ * grad Q x j ∧ grad Q x i * grad Φ x j = grad Q x j * grad Φ x i := by
  intro j Q
  obtain ⟨a, b, hb, hab⟩ := multipliers hn F Φ hF hΦ k hk x hx hmax h₁ hind
  have hθ : θ ≠ 0 := (hind.eq_of_pair (hab.symm.trans he)).2 ▸ hb
  have h (l : Fin n) : grad F x l = μ * grad Φ x l + θ * grad Q x l := congrFun he l
  have hne : μ * grad Φ x j ≠ -θ * grad Q x j := by
    intro hcancel
    apply hx.1.1
    rw [h j, hcancel, neg_mul, neg_add_cancel]
  rw [div_eq_div_iff hx.1.1 hx.1.2, h i, h j, and_iff_right hne]
  constructor
  · intro hratio
    apply mul_left_cancel₀ hθ
    linear_combination hratio
  · intro hcross
    linear_combination θ * hcross

end Economics.SecondBest
