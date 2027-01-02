/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import MathlibExt.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Instances.Matrix

/-!
# Injectivity of mass-action reaction networks and of their fully open extensions

A reaction network `N` with species set `S` and reactions `y → y'`, taken with mass-action
kinetics, has the species formation rate `f_κ(c) = ∑_{y → y'} κ_{y→y'} c^y (y' - y)` for rate
constants `κ` (`ReactionNetwork.massActionField`). The network is injective (`IsInjective`) when,
for all positive rate constants, `f_κ` takes different values at distinct positive states of each
stoichiometric class. This file proves the Jacobian characterization of injectivity of Feliu and
Wiuf and their comparison of a network with its fully open extension `N^o`, obtained by adding the
missing species outflows `S_i → 0` (`fullyOpen`).

## Main definitions

* `IsInjective`, `IsDegenerateSteadyState`;
* `missingOutflows`, `fullyOpen`: the species without an outflow reaction, and the fully open
  extension;
* `openJacobianDet`: the Jacobian determinant of the fully open extension at a positive state `c`,
  with the rate constants of `N` as variables and the added outflows at rate `1`;
* `projectedReactions`, `projectedNetwork`: the projected network `N_I`.

## Main results

* `fderiv_massActionField_apply`: the Jacobian of the mass-action field at a positive state.
* `isInjective_iff_ker_fderiv_inf_eq_bot`: `N` is injective exactly when, at all positive
  states and positive rate constants, the kernel of the Jacobian meets the stoichiometric subspace
  only in `0`.
* `eq_of_isInjective_of_massActionField_eq_zero`, `not_isDegenerateSteadyState_of_isInjective`: an
  injective network has no two distinct positive steady states in one stoichiometric class, and no
  degenerate positive steady state.
* `stoichiometricSubspace_fullyOpen`, `eval_openJacobianDet`: the fully open extension is open,
  and `openJacobianDet` evaluates to its Jacobian determinant at every positive state.
* `isInjective_iff_exists_ker_fderiv_inf_eq_bot`,
  `isInjective_iff_exists_coeff_openJacobianDet_ne_zero`, `isInjective_iff_exists_projectedNetwork`:
  for injective `N^o`, injectivity of `N` is equivalent to the kernel condition at one point, to a
  monomial of degree `dim Γ` in `openJacobianDet`, and to `dim Γ` reactions of a projected network
  with linearly independent reaction vectors and reactant complexes.
* `isInjective_criteria`: these results together. Its first three parts hold for every network; its
  equivalences are stated for closed networks (`Γ ≠ ℝ^S`) whose fully open extension is injective.

## Implementation notes

Networks are the `ReactionNetwork`s of `MathlibExt.Dynamics.PolynomialNetworks.Deficiency`: finite
indexed families of reactions, possibly repeated and possibly with equal reactant and product. The
source works with finite sets of reactions without reactions `y → y`; every result here is proved
for indexed families, and the equivalences of the source's Theorem 9.1 for every network, closed
or not.

The proof of the Jacobian characterization uses `φ(x) = (e^x - 1) / x`: for `a = b ⊙ e^u` and the
logarithmic mean `c = b ⊙ φ(u)` of `a` and `b`, the difference `f_κ(a) - f_κ(b)` is `J_c(f_η)`
applied to `a - b`, for rate constants `η` related to `κ` through `φ`. The equivalences under
injectivity of `N^o` are proved here differently from the source: the Jacobian is restricted to the
stoichiometric subspace `Γ` and written with the rates `κ_r c^{y_r}` and the weights `1 / c`, where
its determinant `D` is affine in each rate and in each weight. Injectivity of `N^o` keeps the
determinant of the restricted Jacobian of `N^o` away from zero for positive outflow rates, and
letting these tend to zero shows that `D` never takes both signs at positive arguments; a function
that is affine in each variable, nonnegative on the positive orthant and zero at one of its points
is zero on all of it. The degree-`dim Γ` part of the Jacobian determinant of `N^o` is `± D`, since
that Jacobian acts as `-1` on the quotient by `Γ`, and the projected-network condition is read off
the values of `D` at indicator vectors of `dim Γ` reactions and `dim Γ` species.

## References

* [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
  kinetics*][feliu2011preclusion] (arXiv:1109.5149v3).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.MassActionInjectivity

open MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*}

/-- **Injective mass-action reaction network.** A reaction network $N$ with a finite set $S$ of
species and finitely many reactions $y \to y'$ is injective if, for all positive rate constants
$\kappa = (\kappa_{y \to y'})$, its mass-action species formation rate
$f_\kappa(c) = \sum_{y \to y'} \kappa_{y \to y'}\, c^y\, (y' - y)$, where
$c^y = \prod_{i \in S} c_i^{y_i}$, takes different values at any two distinct vectors
$a, b \in \mathbb{R}^S_{>0}$ whose difference $a - b$ lies in the stoichiometric subspace $\Gamma$,
the span of the reaction vectors $y' - y$.

Source: introduced here, for the injective networks of [E. Feliu and C. Wiuf, *Preclusion of switch
behavior in reaction networks with mass-action kinetics* (arXiv:1109.5149v3, §2.3, p. 4;
Definition 3.1, p. 5; §5 and Definition 5.1, pp. 9–10)][feliu2011preclusion], which are defined
there for networks whose reactions form a finite set without reactions $y \to y$ (Definition 2.1,
p. 3). -/
def IsInjective [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) : Prop :=
  ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∀ a b : S → ℝ, (∀ s, 0 < a s) → (∀ s, 0 < b s) →
    a - b ∈ N.stoichiometricSubspace → N.massActionField k a = N.massActionField k b → a = b

/-- The derivative of the monomial `x ↦ ∏_t x_t ^ n_t` at a point with positive coordinates. -/
private theorem hasFDerivAt_monomial [Fintype S] (n : S → ℕ) {c : S → ℝ} (hc : ∀ s, 0 < c s) :
    HasFDerivAt (fun x : S → ℝ => ∏ t, x t ^ n t)
      ((∏ t, c t ^ n t) • ∑ t, ((n t : ℝ) / c t) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) t) c := by
  classical
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (x := c)
    (g := fun t (x : S → ℝ) => x t ^ n t)
    (g' := fun t =>
      (n t • c t ^ (n t - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) t)
    (fun t _ => (hasFDerivAt_apply t c).pow (n t))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hct : c t ≠ 0 := (hc t).ne'
  rw [← Finset.mul_prod_erase Finset.univ (fun j => c j ^ n j) (Finset.mem_univ t)]
  rcases Nat.eq_zero_or_pos (n t) with h0 | hpos
  · simp [h0]
  · obtain ⟨m, hm⟩ : ∃ m, n t = m + 1 := ⟨n t - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    field_simp
    ring

/-- The mass-action field as a sum of scaled reaction vectors. -/
private theorem massActionField_eq_sum_smul [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) :
    N.massActionField k = fun x => ∑ r, N.rate k x r • fun i => ((N.prod r i : ℝ) - N.src r i) := by
  funext x i
  simp [ReactionNetwork.massActionField, ReactionNetwork.rate, Finset.sum_apply]

/-- The Jacobian of the mass-action field at a point with positive coordinates, as a continuous
linear map. -/
private theorem hasFDerivAt_massActionField [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) {c : S → ℝ} (hc : ∀ s, 0 < c s) :
    HasFDerivAt (N.massActionField k)
      (∑ r, N.rate k c r • (∑ t, ((N.src r t : ℝ) / c t) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) t).smulRight
        (fun i => ((N.prod r i : ℝ) - N.src r i))) c := by
  rw [massActionField_eq_sum_smul]
  have hr : ∀ r ∈ (Finset.univ : Finset ρ), HasFDerivAt
      (fun x : S → ℝ => N.rate k x r • fun i => ((N.prod r i : ℝ) - N.src r i))
      (N.rate k c r • (∑ t, ((N.src r t : ℝ) / c t) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) t).smulRight
          (fun i => ((N.prod r i : ℝ) - N.src r i))) c := by
    intro r _
    have h := ((hasFDerivAt_monomial (N.src r) hc).const_mul (k r)).smul_const
      (fun i => ((N.prod r i : ℝ) - N.src r i))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [ReactionNetwork.rate, smul_smul, mul_assoc]
  have h := HasFDerivAt.sum hr
  rwa [Finset.sum_fn] at h

/-- **The Jacobian of the mass-action field.** Let $N$ be a reaction network with a finite set $S$
of species and finitely many reactions $y \to y'$, let $\kappa = (\kappa_{y \to y'})$ be real rate
constants, and let $f_\kappa(x) = \sum_{y \to y'} \kappa_{y \to y'}\, x^y\, (y' - y)$, where
$x^y = \prod_{i \in S} x_i^{y_i}$, be its mass-action field. At every $c \in \mathbb{R}^S_{>0}$ the
Jacobian $J_c(f_\kappa)$ maps $v \in \mathbb{R}^S$ to
$\sum_{y \to y'} \kappa_{y \to y'}\, c^y \bigl(\sum_{i \in S} y_i v_i / c_i\bigr)(y' - y)$.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, (4.2), p. 7)][feliu2011preclusion], for positive rate constants and
networks whose reactions form a finite set without reactions $y \to y$ (Definition 2.1, p. 3); the
statement for real rate constants and finite indexed families of reactions is derived here. -/
theorem fderiv_massActionField_apply [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) {c : S → ℝ} (hc : ∀ s, 0 < c s) (v : S → ℝ) :
    fderiv ℝ (N.massActionField k) c v =
      ∑ r, (N.rate k c r * ∑ t, (N.src r t : ℝ) * v t / c t) •
        fun i => ((N.prod r i : ℝ) - N.src r i) := by
  rw [(hasFDerivAt_massActionField N k hc).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_sum,
    ContinuousLinearMap.proj_apply, smul_eq_mul, smul_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

-- The same `dslope Real.exp 0` construction appears in the private lemmas `expSlope_pos` and
-- `expSlope_mul` of
-- `Domains.Biology.Biophysics.InjectivityCriterionIsInjectiveIffJacobianDetNeZero`; the lemmas
-- below are proved here independently.
/-- `x ↦ (e^x - 1) / x`, extended by `1` at `0`. -/
private noncomputable def expSlope (x : ℝ) : ℝ := dslope Real.exp 0 x

private theorem expSlope_pos' (x : ℝ) : 0 < expSlope x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [expSlope, dslope_same]
  · rw [expSlope, dslope_of_ne _ hx]
    exact (Real.exp_strictMono.strictMonoOn Set.univ).slope_pos (Set.mem_univ _) (Set.mem_univ _)
      hx.symm

private theorem mul_expSlope (x : ℝ) : x * expSlope x = Real.exp x - 1 := by
  simpa [expSlope] using sub_smul_dslope Real.exp 0 x

/-- `b (e^x - 1) = b φ(x) x` for `φ(x) = (e^x - 1) / x`. -/
private theorem mul_exp_sub_self (b x : ℝ) : b * Real.exp x - b = b * expSlope x * x := by
  rw [mul_assoc, mul_comm (expSlope x), mul_expSlope]
  ring

/-- Positive rate constants and concentrations give positive rates. -/
private theorem rate_pos [Fintype S] (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) (r : ρ) : 0 < N.rate k c r :=
  mul_pos (hk r) (Finset.prod_pos fun s _ => pow_pos (hc s) _)

/-- The key identity behind the Jacobian characterization: the difference of two mass-action fields
at `b ⊙ e^u` and `b` is a Jacobian at `b ⊙ φ(u)` applied to `b ⊙ φ(u) ⊙ u`, for rate constants
related through `φ`. -/
private theorem massActionField_sub_eq_fderiv [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {κ η : ρ → ℝ} {b u : S → ℝ} (hb : ∀ s, 0 < b s)
    (hrel : ∀ r, N.rate η (fun s => b s * expSlope (u s)) r =
      N.rate κ b r * expSlope (∑ t, (N.src r t : ℝ) * u t)) :
    N.massActionField κ (fun s => b s * Real.exp (u s)) - N.massActionField κ b =
      fderiv ℝ (N.massActionField η) (fun s => b s * expSlope (u s))
        (fun s => b s * expSlope (u s) * u s) := by
  have hc : ∀ s, 0 < b s * expSlope (u s) := fun s => mul_pos (hb s) (expSlope_pos' _)
  rw [fderiv_massActionField_apply N η hc, massActionField_eq_sum_smul N κ]
  simp only []
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sub_smul]
  congr 1
  have hsum : ∑ t, (N.src r t : ℝ) * (b t * expSlope (u t) * u t) / (b t * expSlope (u t)) =
      ∑ t, (N.src r t : ℝ) * u t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp [(hb t).ne', (expSlope_pos' (u t)).ne']
  rw [hsum, hrel r, mul_assoc, mul_comm (expSlope _), mul_expSlope]
  simp only [ReactionNetwork.rate, mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul,
    ← Real.exp_sum]
  ring

/-- **Jacobian characterization of injectivity.** Let $N$ be a reaction network with a finite set
$S$ of species and finitely many reactions $y \to y'$, with stoichiometric subspace $\Gamma$ (the
span of the reaction vectors $y' - y$) and mass-action species formation rate
$f_\kappa(c) = \sum_{y \to y'} \kappa_{y \to y'}\, c^y\, (y' - y)$, where
$c^y = \prod_{i \in S} c_i^{y_i}$, for rate constants $\kappa = (\kappa_{y \to y'})$. Then $N$ is
injective (for all positive $\kappa$, the values $f_\kappa(a)$ and $f_\kappa(b)$ differ for all
distinct $a, b \in \mathbb{R}^S_{>0}$ with $a - b \in \Gamma$) exactly when, for all positive
$\kappa$ and all $c \in \mathbb{R}^S_{>0}$, the kernel of the Jacobian $J_c(f_\kappa)$ meets
$\Gamma$ only in $0$.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, Theorem 5.6, p. 12)][feliu2011preclusion], for networks whose
reactions form a finite set without reactions $y \to y$ (Definition 2.1, p. 3); the statement for
finite indexed families of reactions is derived here. -/
theorem isInjective_iff_ker_fderiv_inf_eq_bot [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) :
    IsInjective N ↔ ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∀ c : S → ℝ, (∀ s, 0 < c s) →
      LinearMap.ker (fderiv ℝ (N.massActionField k) c).toLinearMap ⊓
        N.stoichiometricSubspace = ⊥ := by
  constructor
  · intro hN η hη c hc
    rw [eq_bot_iff]
    intro γ hγmem
    obtain ⟨hker, hΓ⟩ := Submodule.mem_inf.mp hγmem
    have hker : fderiv ℝ (N.massActionField η) c γ = 0 := LinearMap.mem_ker.mp hker
    rw [Submodule.mem_bot]
    set u : S → ℝ := fun s => γ s / c s with hu
    set b : S → ℝ := fun s => c s / expSlope (u s) with hbdef
    have hb : ∀ s, 0 < b s := fun s => div_pos (hc s) (expSlope_pos' _)
    have hcb : (fun s => b s * expSlope (u s)) = c := by
      funext s
      simp only [hbdef]
      field_simp [(expSlope_pos' (u s)).ne']
    have hγ : (fun s => b s * expSlope (u s) * u s) = γ := by
      funext s
      have h : b s * expSlope (u s) = c s := congrFun hcb s
      rw [h]
      simp only [hu]
      field_simp [(hc s).ne']
    set κ : ρ → ℝ := fun r => N.rate η c r /
      ((∏ t, b t ^ N.src r t) * expSlope (∑ t, (N.src r t : ℝ) * u t)) with hκdef
    have hprod : ∀ r, 0 < ∏ t, b t ^ N.src r t := fun r =>
      Finset.prod_pos fun t _ => pow_pos (hb t) _
    have hκ : ∀ r, 0 < κ r := fun r =>
      div_pos (rate_pos N hη hc r) (mul_pos (hprod r) (expSlope_pos' _))
    have hrel : ∀ r, N.rate η (fun s => b s * expSlope (u s)) r =
        N.rate κ b r * expSlope (∑ t, (N.src r t : ℝ) * u t) := by
      intro r
      rw [hcb, show N.rate κ b r = κ r * ∏ t, b t ^ N.src r t from rfl]
      have h1 := (hprod r).ne'
      have h2 := (expSlope_pos' (∑ t, (N.src r t : ℝ) * u t)).ne'
      simp only [hκdef]
      field_simp
    have key := massActionField_sub_eq_fderiv N hb hrel
    rw [hcb, hγ, hker] at key
    have heq := hN κ hκ (fun s => b s * Real.exp (u s)) b
      (fun s => mul_pos (hb s) (Real.exp_pos _)) hb ?_ (sub_eq_zero.mp key)
    · rw [← hγ]
      funext s
      have hs := congrFun heq s
      have hexp : Real.exp (u s) = 1 := by
        have := mul_left_cancel₀ (hb s).ne' (hs.trans (mul_one (b s)).symm)
        exact this
      have hus : u s = 0 := by simpa using hexp
      simp [hus]
    · have hdiff : (fun s => b s * Real.exp (u s)) - b = fun s => b s * expSlope (u s) * u s := by
        funext s
        exact mul_exp_sub_self _ _
      rw [hdiff, hγ]
      exact hΓ
  · intro hJ κ hκ a b ha hb hΓ hab
    set u : S → ℝ := fun s => Real.log (a s) - Real.log (b s) with hu
    have hab' : (fun s => b s * Real.exp (u s)) = a := by
      funext s
      simp only [hu]
      rw [Real.exp_sub, Real.exp_log (ha s), Real.exp_log (hb s)]
      field_simp [(hb s).ne']
    set c : S → ℝ := fun s => b s * expSlope (u s) with hcdef
    have hc : ∀ s, 0 < c s := fun s => mul_pos (hb s) (expSlope_pos' _)
    set η : ρ → ℝ := fun r => N.rate κ b r * expSlope (∑ t, (N.src r t : ℝ) * u t) /
      ∏ t, c t ^ N.src r t with hηdef
    have hcprod : ∀ r, 0 < ∏ t, c t ^ N.src r t := fun r =>
      Finset.prod_pos fun t _ => pow_pos (hc t) _
    have hη : ∀ r, 0 < η r := fun r =>
      div_pos (mul_pos (rate_pos N hκ hb r) (expSlope_pos' _)) (hcprod r)
    have hrel : ∀ r, N.rate η c r = N.rate κ b r * expSlope (∑ t, (N.src r t : ℝ) * u t) :=
      fun r => div_mul_cancel₀ _ (hcprod r).ne'
    have key := massActionField_sub_eq_fderiv N hb hrel
    rw [hab', hab, sub_self] at key
    have hdiff : (fun s => b s * expSlope (u s) * u s) = a - b := by
      rw [← hab']
      funext s
      exact (mul_exp_sub_self _ _).symm
    have hmem : (fun s => b s * expSlope (u s) * u s) ∈
        LinearMap.ker (fderiv ℝ (N.massActionField η) c).toLinearMap ⊓
          N.stoichiometricSubspace := by
      refine Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr key.symm, ?_⟩
      rw [hdiff]
      exact hΓ
    rw [hJ η hη c hc, Submodule.mem_bot, hdiff] at hmem
    exact sub_eq_zero.mp hmem

/-- **Positive steady states are unique in each class.** Let $N$ be a reaction network with a finite
set $S$ of species and finitely many reactions $y \to y'$, with stoichiometric subspace $\Gamma$
(the span of the reaction vectors $y' - y$) and mass-action species formation rate
$f_\kappa(c) = \sum_{y \to y'} \kappa_{y \to y'}\, c^y\, (y' - y)$, where
$c^y = \prod_{i \in S} c_i^{y_i}$, and let $N$ be injective: for all positive rate constants
$\kappa$, $f_\kappa(a) \ne f_\kappa(b)$ for all distinct $a, b \in \mathbb{R}^S_{>0}$ with
$a - b \in \Gamma$. For positive rate constants $\kappa$, if $a, b \in \mathbb{R}^S_{>0}$ satisfy
$f_\kappa(a) = 0$, $f_\kappa(b) = 0$ and $a - b \in \Gamma$, then $a = b$.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, the paragraph after Remark 5.5, p. 11)][feliu2011preclusion], for
networks whose reactions form a finite set without reactions $y \to y$ (Definition 2.1, p. 3); the
statement for finite indexed families of reactions is derived here. -/
theorem eq_of_isInjective_of_massActionField_eq_zero [Fintype S] [Fintype ρ]
    {N : ReactionNetwork S ρ} (hN : IsInjective N) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {a b : S → ℝ} (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s)
    (hab : a - b ∈ N.stoichiometricSubspace) (hfa : N.massActionField k a = 0)
    (hfb : N.massActionField k b = 0) : a = b :=
  hN k hk a b ha hb hab (hfa.trans hfb.symm)

/-- For a reaction network $N$ with a finite set $S$ of species and finitely many reactions
$y \to y'$, with stoichiometric subspace $\Gamma$ (the span of the reaction vectors $y' - y$), real
rate constants $\kappa = (\kappa_{y \to y'})$ and mass-action field
$f_\kappa(x) = \sum_{y \to y'} \kappa_{y \to y'}\, x^y\, (y' - y)$, where
$x^y = \prod_{i \in S} x_i^{y_i}$, a vector $c \in \mathbb{R}^S$ is a degenerate steady state if
$f_\kappa(c) = 0$ and the kernel of the Jacobian $J_c(f_\kappa)$ contains a nonzero vector of
$\Gamma$.

Source: introduced here, for the degenerate steady states of [E. Feliu and C. Wiuf, *Preclusion of
switch behavior in reaction networks with mass-action kinetics* (arXiv:1109.5149v3, Definition 4.1,
p. 7)][feliu2011preclusion], which are defined there for positive rate constants and networks whose
reactions form a finite set without reactions $y \to y$ (Definition 2.1, p. 3). -/
def IsDegenerateSteadyState [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (c : S → ℝ) : Prop :=
  N.massActionField k c = 0 ∧
    LinearMap.ker (fderiv ℝ (N.massActionField k) c).toLinearMap ⊓ N.stoichiometricSubspace ≠ ⊥

/-- **An injective network has no degenerate positive steady state.** Let $N$ be a reaction network
with a finite set $S$ of species and finitely many reactions $y \to y'$, with stoichiometric
subspace $\Gamma$ (the span of the reaction vectors $y' - y$) and mass-action field
$f_\kappa(x) = \sum_{y \to y'} \kappa_{y \to y'}\, x^y\, (y' - y)$, where
$x^y = \prod_{i \in S} x_i^{y_i}$, and let $N$ be injective: for all positive rate constants
$\kappa$, $f_\kappa(a) \ne f_\kappa(b)$ for all distinct $a, b \in \mathbb{R}^S_{>0}$ with
$a - b \in \Gamma$. For positive rate constants $\kappa$, no $c \in \mathbb{R}^S_{>0}$ is a
degenerate steady state of $f_\kappa$: $f_\kappa(c) = 0$ and a nonzero vector of $\Gamma$ in the
kernel of the Jacobian $J_c(f_\kappa)$ do not both occur.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, Corollary 5.12, p. 13)][feliu2011preclusion], for networks whose
reactions form a finite set without reactions $y \to y$ (Definition 2.1, p. 3); the statement for
finite indexed families of reactions is derived here. -/
theorem not_isDegenerateSteadyState_of_isInjective [Fintype S] [Fintype ρ]
    {N : ReactionNetwork S ρ} (hN : IsInjective N) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) : ¬ IsDegenerateSteadyState N k c :=
  fun h => h.2 ((isInjective_iff_ker_fderiv_inf_eq_bot N).mp hN k hk c hc)

/-- For a reaction network $N$ with a finite set $S$ of species and finitely many reactions, the set
$O(N) \subseteq S$ of the species $i$ for which $N$ has no outflow reaction $S_i \to 0$, that is, no
reaction whose reactant complex is $S_i$ (coefficient $1$ at $i$ and $0$ elsewhere) and whose
product complex is $0$.

Source: introduced here, for the set $O(N)$ of [E. Feliu and C. Wiuf, *Preclusion of switch behavior
in reaction networks with mass-action kinetics* (arXiv:1109.5149v3, §7,
p. 17)][feliu2011preclusion], which is defined there for closed networks whose reactions form a
finite set without reactions $y \to y$ (Definition 2.1, p. 3). -/
def missingOutflows [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ) :
    Finset S :=
  Finset.univ.filter fun i => ∀ r, ¬ (N.src r = Pi.single i 1 ∧ N.prod r = 0)

/-- The fully open extension $N^o$ of a reaction network $N$ with a finite set $S$ of species and
finitely many reactions: the network on $S$ whose reactions are those of $N$ together with one
outflow reaction $S_i \to 0$, of reactant complex $S_i$ (coefficient $1$ at $i$ and $0$ elsewhere)
and product complex $0$, for each species $i$ for which $N$ has no outflow reaction $S_i \to 0$
(`missingOutflows`).

Source: introduced here, for the fully open networks $N^o$ of [E. Feliu and C. Wiuf, *Preclusion of
switch behavior in reaction networks with mass-action kinetics* (arXiv:1109.5149v3, Definition 3.7,
p. 6; §7, p. 17)][feliu2011preclusion], which are defined there for networks whose reactions form a
finite set without reactions $y \to y$ (Definition 2.1, p. 3). -/
def fullyOpen [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ) :
    ReactionNetwork S (ρ ⊕ missingOutflows N) where
  src := Sum.elim N.src fun i => Pi.single (i : S) 1
  prod := Sum.elim N.prod fun _ => 0

/-- For a reaction network $N$ with a finite set $S$ of species and finitely many reactions $r$,
$y_r \to y'_r$, and a vector $c \in \mathbb{R}^S$, the polynomial, in the variables
$\kappa = (\kappa_r)_r$ (one rate constant per reaction of $N$), given by the determinant of the
$S \times S$ matrix whose $(i, j)$ entry is
$\sum_r \kappa_r\, c^{y_r}\, (y_{r,j} / c_j)\, (y'_{r,i} - y_{r,i})$, minus $1$ when $i = j$ and
$i \in O(N)$; here $c^y = \prod_{i \in S} c_i^{y_i}$, $O(N)$ is the set of species without an
outflow reaction $S_i \to 0$ in $N$ (`missingOutflows`), and $x / 0 = 0$ by convention.

Source: introduced here, for the Jacobian determinant of the species formation rate of the fully
open network, with rate constant $1$ on each added outflow reaction, viewed as a polynomial function
of the other rate constants, of [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction
networks with mass-action kinetics* (arXiv:1109.5149v3, §7, p. 17; Theorem 9.1(ii),
p. 22)][feliu2011preclusion], which is defined there for closed networks whose reactions form a
finite set without reactions $y \to y$ (Definition 2.1, p. 3). -/
noncomputable def openJacobianDet [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (c : S → ℝ) : MvPolynomial ρ ℝ :=
  Matrix.det (Matrix.of fun i j : S =>
    ((∑ r, MvPolynomial.X r * MvPolynomial.C ((∏ t, c t ^ N.src r t) * ((N.src r j : ℝ) / c j) *
      ((N.prod r i : ℝ) - N.src r i))) -
    if i = j ∧ i ∈ missingOutflows N then 1 else 0 : MvPolynomial ρ ℝ))

/-- For a reaction network $N$ with a finite set $S$ of species and finitely many reactions
$y \to y'$, and a set $I \subseteq S$, the reactions of the projected network $N_I$: the pairs
$(\pi_I(y), \pi_I(y'))$ of complexes on the species outside $I$, for the reactions $y \to y'$ of
$N$, where $\pi_I$ forgets the coordinates in $I$; each pair is taken once and the pair $(0, 0)$ is
left out.

Source: introduced here, for the projected network $N_I$ of [E. Feliu and C. Wiuf, *Preclusion of
switch behavior in reaction networks with mass-action kinetics* (arXiv:1109.5149v3, §8,
p. 20)][feliu2011preclusion], which is defined there for networks whose reactions form a finite set
without reactions $y \to y$ (Definition 2.1, p. 3) and for sets $I$ of $n - s$ species without an
outflow reaction in $N$, where $n$ counts the species and $s$ is the dimension of the stoichiometric
subspace. -/
def projectedReactions [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (I : Finset S) : Finset (({i // i ∉ I} → ℕ) × ({i // i ∉ I} → ℕ)) :=
  (Finset.univ.image fun r =>
    ((fun i : {i // i ∉ I} => N.src r i), fun i : {i // i ∉ I} => N.prod r i)).erase 0

/-- The projected network $N_I$ of a reaction network $N$ with a finite set $S$ of species and
finitely many reactions $y \to y'$, for a set $I \subseteq S$: its species are those outside $I$,
and its reactions are the pairs $\pi_I(y) \to \pi_I(y')$ for the reactions $y \to y'$ of $N$, where
$\pi_I$ forgets the coordinates in $I$, each pair taken once and the pair $0 \to 0$ left out
(`projectedReactions`).

Source: introduced here, for the projected network $N_I$ of [E. Feliu and C. Wiuf, *Preclusion of
switch behavior in reaction networks with mass-action kinetics* (arXiv:1109.5149v3, §8,
p. 20)][feliu2011preclusion], which is defined there for networks whose reactions form a finite set
without reactions $y \to y$ (Definition 2.1, p. 3) and for sets $I$ of $n - s$ species without an
outflow reaction in $N$, where $n$ counts the species and $s$ is the dimension of the stoichiometric
subspace. -/
def projectedNetwork [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (I : Finset S) : ReactionNetwork {i // i ∉ I} (projectedReactions N I) where
  src p := p.1.1
  prod p := p.1.2

/-- The standard basis vector of a species with an outflow reaction in `N` lies in the
stoichiometric subspace of `N`. -/
private theorem single_mem_of_not_mem_missingOutflows [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {i : S} (hi : i ∉ missingOutflows N) :
    (fun j => if i = j then (1 : ℝ) else 0) ∈ N.stoichiometricSubspace := by
  simp only [missingOutflows, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
    not_not] at hi
  obtain ⟨r, hsrc, hprod⟩ := hi
  have key : (fun j => (N.prod r j : ℝ) - N.src r j) ∈ N.stoichiometricSubspace :=
    Submodule.subset_span ⟨r, rfl⟩
  convert neg_mem key using 1
  funext j
  simp only [hsrc, hprod, Pi.zero_apply, Nat.cast_zero, Pi.neg_apply, zero_sub, neg_neg]
  by_cases hj : i = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

/-- Every species has an outflow reaction in the fully open extension, so every standard basis
vector lies in its stoichiometric subspace. -/
private theorem single_mem_fullyOpen [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (i : S) :
    (fun j => if i = j then (1 : ℝ) else 0) ∈ (fullyOpen N).stoichiometricSubspace := by
  refine single_mem_of_not_mem_missingOutflows (fullyOpen N) fun hi => ?_
  have h := (Finset.mem_filter.mp hi).2
  have hN : i ∈ missingOutflows N :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun r => h (Sum.inl r)⟩
  exact h (Sum.inr ⟨i, hN⟩) ⟨rfl, rfl⟩

/-- **The fully open extension is open.** For a reaction network $N$ with a finite set $S$ of
species and finitely many reactions, the stoichiometric subspace of its fully open extension $N^o$
(the reactions of $N$ together with an outflow reaction $S_i \to 0$ for each species $i$ without
one), that is, the span of the reaction vectors of $N^o$, is all of $\mathbb{R}^S$.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, Lemma 3.6 and the paragraph after Definition 3.7,
p. 6)][feliu2011preclusion], for networks whose reactions form a finite set without reactions
$y \to y$ (Definition 2.1, p. 3); the statement for finite indexed families of reactions is derived
here. -/
theorem stoichiometricSubspace_fullyOpen [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) : (fullyOpen N).stoichiometricSubspace = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun v => ?_
  rw [pi_eq_sum_univ v]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (v i) (single_mem_fullyOpen N i)


/-- The reaction vector `y' - y` of the reaction `r`, in the stoichiometric subspace. -/
private def reactionVec (N : ReactionNetwork S ρ) (r : ρ) : N.stoichiometricSubspace :=
  ⟨fun i => (N.prod r i : ℝ) - N.src r i, Submodule.subset_span ⟨r, rfl⟩⟩

/-- The linear form `v ↦ ∑_t y_t u_t v_t` on the stoichiometric subspace. -/
private def weightForm [Fintype S] (N : ReactionNetwork S ρ) (y : S → ℕ) (u : S → ℝ) :
    N.stoichiometricSubspace →ₗ[ℝ] ℝ :=
  (∑ t, ((y t : ℝ) * u t) • LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) t) ∘ₗ
    N.stoichiometricSubspace.subtype

private theorem weightForm_apply [Fintype S] (N : ReactionNetwork S ρ) (y : S → ℕ) (u : S → ℝ)
    (v : N.stoichiometricSubspace) :
    weightForm N y u v = ∑ t, (y t : ℝ) * u t * (v : S → ℝ) t := by
  simp [weightForm]

/-- The endomorphism `v ↦ ∑_r κ_r (∑_t y_{r,t} u_t v_t) (y'_r - y_r)` of the stoichiometric
subspace. With `κ_r = k_r c^{y_r}` and `u = 1 / c` it is the Jacobian `J_c(f_k)` there. -/
private def jacOn [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (u : S → ℝ) :
    N.stoichiometricSubspace →ₗ[ℝ] N.stoichiometricSubspace :=
  ∑ r, κ r • (weightForm N (N.src r) u).smulRight (reactionVec N r)

private theorem coe_jacOn_apply [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (u : S → ℝ)
    (v : N.stoichiometricSubspace) :
    ((jacOn N κ u v : N.stoichiometricSubspace) : S → ℝ) =
      ∑ r, (κ r * ∑ t, (N.src r t : ℝ) * u t * (v : S → ℝ) t) •
        fun i => ((N.prod r i : ℝ) - N.src r i) := by
  simp [jacOn, weightForm_apply, reactionVec, smul_smul]

/-- At a positive state the Jacobian of the mass-action field acts on the stoichiometric subspace as
`jacOn` at the rates `k_r c^{y_r}` and the weights `1 / c`. -/
private theorem fderiv_apply_eq_jacOn [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) {c : S → ℝ}
    (hc : ∀ s, 0 < c s) (v : N.stoichiometricSubspace) :
    fderiv ℝ (N.massActionField k) c v =
      (jacOn N (fun r => N.rate k c r) (fun s => (c s)⁻¹) v : S → ℝ) := by
  rw [fderiv_massActionField_apply N k hc, coe_jacOn_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [div_eq_mul_inv]
  ring

/-- The kernel condition of the Jacobian characterization as a determinant condition, at a positive
state. -/
private theorem ker_inf_eq_bot_iff_det_ne_zero [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) :
    LinearMap.ker (fderiv ℝ (N.massActionField k) c).toLinearMap ⊓
        N.stoichiometricSubspace = ⊥ ↔
      LinearMap.det (jacOn N (fun r => N.rate k c r) fun s => (c s)⁻¹) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot',
    Submodule.eq_bot_iff]
  have h : ∀ v : N.stoichiometricSubspace,
      jacOn N (fun r => N.rate k c r) (fun s => (c s)⁻¹) v = 0 ↔
      fderiv ℝ (N.massActionField k) c v = 0 := fun v => by
    rw [fderiv_apply_eq_jacOn N k hc, Submodule.coe_eq_zero]
  exact ⟨fun H v hv => Subtype.ext (H v ⟨(h v).mp hv, v.2⟩),
    fun H v hv => congrArg Subtype.val (H ⟨v, hv.2⟩ ((h _).mpr hv.1))⟩

/-- The coordinate projection `v ↦ (v_i [i has no outflow in N])_i`. -/
private def outflowDiag [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun v i := if i ∈ missingOutflows N then v i else 0
  map_add' v w := by
    funext i
    by_cases hi : i ∈ missingOutflows N <;> simp [hi]
  map_smul' a v := by
    funext i
    by_cases hi : i ∈ missingOutflows N <;> simp [hi]

private theorem sub_outflowDiag_mem [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (v : S → ℝ) :
    v - outflowDiag N v ∈ N.stoichiometricSubspace := by
  have hsum : (∑ i ∈ Finset.univ.filter (fun i => i ∉ missingOutflows N),
      v i • fun j => if i = j then (1 : ℝ) else 0) ∈ N.stoichiometricSubspace :=
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (single_mem_of_not_mem_missingOutflows N (Finset.mem_filter.mp hi).2)
  convert hsum using 1
  funext j
  simp only [outflowDiag, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases hj : j ∈ missingOutflows N <;> simp [hj]

private theorem outflowDiag_mem [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {v : S → ℝ} (hv : v ∈ N.stoichiometricSubspace) :
    outflowDiag N v ∈ N.stoichiometricSubspace := by
  have h := Submodule.sub_mem _ hv (sub_outflowDiag_mem N v)
  rwa [sub_sub_cancel] at h

/-- The coordinate projection onto the species without an outflow in `N`, on the stoichiometric
subspace. -/
private def outflowOn [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ) :
    N.stoichiometricSubspace →ₗ[ℝ] N.stoichiometricSubspace :=
  (outflowDiag N).restrict fun _ hv => outflowDiag_mem N hv

/-- The Jacobian of the mass-action field depends linearly on the rate constants. -/
private theorem fderiv_massActionField_smul_apply [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (t : ℝ) {c : S → ℝ} (hc : ∀ s, 0 < c s)
    (v : S → ℝ) :
    fderiv ℝ (N.massActionField (t • κ)) c v = t • fderiv ℝ (N.massActionField κ) c v := by
  rw [fderiv_massActionField_apply N _ hc, fderiv_massActionField_apply N _ hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul]
  congr 1
  simp only [ReactionNetwork.rate, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Jacobian of the fully open extension, with rates `κ` on the reactions of `N` and `t` on the
added outflows, is the Jacobian of `N` minus `t` times the projection onto the species without an
outflow in `N`. -/
private theorem fderiv_fullyOpen_apply [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (t : ℝ) {c : S → ℝ} (hc : ∀ s, 0 < c s)
    (v : S → ℝ) :
    fderiv ℝ ((fullyOpen N).massActionField (Sum.elim κ fun _ => t)) c v =
      fderiv ℝ (N.massActionField κ) c v - t • outflowDiag N v := by
  rw [fderiv_massActionField_apply _ _ hc, fderiv_massActionField_apply N κ hc,
    Fintype.sum_sum_type, sub_eq_add_neg]
  congr 1
  funext j
  simp only [fullyOpen, Sum.elim_inr, ReactionNetwork.rate, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, Nat.cast_zero, zero_sub, Pi.neg_apply, outflowDiag,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ x : missingOutflows N,
      ((t * ∏ s, c s ^ (Pi.single (x : S) (1 : ℕ) : S → ℕ) s) *
          ∑ s, (((Pi.single (x : S) (1 : ℕ) : S → ℕ) s : ℕ) : ℝ) * v s / c s) *
        -(((Pi.single (x : S) (1 : ℕ) : S → ℕ) j : ℕ) : ℝ) =
      -(t * if (x : S) = j then v j else 0) := by
    intro x
    have hx := (hc x).ne'
    simp only [Pi.single_apply, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
      zero_mul]
    by_cases h : (x : S) = j
    · subst h
      simp only [ite_true, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ]
      field_simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun x _ => hterm x,
    Finset.sum_coe_sort (missingOutflows N) (fun i => -(t * if i = j then v j else 0))]
  simp [Finset.sum_neg_distrib, Finset.sum_ite_eq']

/-- For positive concentrations `c`, the rate constants `κ_r / c^{y_r}` give the rates `κ`. -/
private theorem rate_div_prod [Fintype S] (N : ReactionNetwork S ρ) (κ : ρ → ℝ) {c : S → ℝ}
    (hc : ∀ s, 0 < c s) : (fun r => N.rate (fun r => κ r / ∏ s, c s ^ N.src r s) c r) = κ :=
  funext fun _ => div_mul_cancel₀ _ (Finset.prod_pos fun s _ => pow_pos (hc s) _).ne'

/-- The Jacobian of the fully open extension, at the weights `u`, the rates `κ̃ / c^y` on the
reactions of `N` and `t` on the added outflows, acts on the stoichiometric subspace of `N` as `jacOn
N κ̃ u - t • outflowOn N`. -/
private theorem fderiv_fullyOpen_apply_eq_jacOn [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) {u : S → ℝ} (hu : ∀ s, 0 < u s) (t : ℝ)
    (v : N.stoichiometricSubspace) :
    fderiv ℝ ((fullyOpen N).massActionField
        (Sum.elim (fun r => κ r / ∏ s, (u s)⁻¹ ^ N.src r s) fun _ => t)) (fun s => (u s)⁻¹) v =
      ((jacOn N κ u - t • outflowOn N) v : S → ℝ) := by
  have hc : ∀ s, 0 < (u s)⁻¹ := fun s => inv_pos.mpr (hu s)
  rw [fderiv_fullyOpen_apply N _ t hc, fderiv_apply_eq_jacOn N _ hc v, rate_div_prod N κ hc,
    LinearMap.sub_apply, Submodule.coe_sub, LinearMap.smul_apply, Submodule.coe_smul]
  simp only [inv_inv]
  rfl

/-- If the fully open extension is injective, `jacOn N κ u - t • outflowOn N` is invertible for all
positive `κ`, `u` and `t`. -/
private theorem det_jacOn_sub_ne_zero [Fintype S] [DecidableEq S] [Fintype ρ]
    {N : ReactionNetwork S ρ} (hopen : IsInjective (fullyOpen N)) {κ : ρ → ℝ} {u : S → ℝ}
    (hκ : ∀ r, 0 < κ r) (hu : ∀ s, 0 < u s) {t : ℝ} (ht : 0 < t) :
    LinearMap.det (jacOn N κ u - t • outflowOn N) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hc : ∀ s, 0 < (u s)⁻¹ := fun s => inv_pos.mpr (hu s)
  have hk : ∀ i, 0 < (Sum.elim (fun r => κ r / ∏ s, (u s)⁻¹ ^ N.src r s) fun _ => t :
      ρ ⊕ missingOutflows N → ℝ) i := by
    rintro (r | i)
    · exact div_pos (hκ r) (Finset.prod_pos fun s _ => pow_pos (hc s) _)
    · exact ht
  have hJ := (isInjective_iff_ker_fderiv_inf_eq_bot (fullyOpen N)).mp hopen _ hk _ hc
  rw [stoichiometricSubspace_fullyOpen, inf_top_eq] at hJ
  have hmem : (v : S → ℝ) ∈ LinearMap.ker (fderiv ℝ ((fullyOpen N).massActionField
      (Sum.elim (fun r => κ r / ∏ s, (u s)⁻¹ ^ N.src r s) fun _ => t))
        (fun s => (u s)⁻¹)).toLinearMap := by
    rw [LinearMap.mem_ker]
    change fderiv ℝ _ _ (v : S → ℝ) = 0
    rw [fderiv_fullyOpen_apply_eq_jacOn N κ hu t v, hv]
    rfl
  rw [hJ, Submodule.mem_bot] at hmem
  rw [Submodule.mem_bot]
  exact Subtype.ext hmem

/-- The determinant of `jacOn N κ u - t • outflowOn N` depends continuously on `(κ, u, t)`. -/
private theorem continuous_det_jacOn_sub [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) :
    Continuous fun q : (ρ → ℝ) × (S → ℝ) × ℝ =>
      LinearMap.det (jacOn N q.1 q.2.1 - q.2.2 • outflowOn N) := by
  let b := Module.finBasis ℝ N.stoichiometricSubspace
  have h : (fun q : (ρ → ℝ) × (S → ℝ) × ℝ =>
      LinearMap.det (jacOn N q.1 q.2.1 - q.2.2 • outflowOn N)) = fun q =>
      (Matrix.of fun i j => ∑ r, q.1 r * (∑ s, (N.src r s : ℝ) * q.2.1 s * (b j : S → ℝ) s) *
        b.repr (reactionVec N r) i - q.2.2 * b.repr (outflowOn N (b j)) i).det := by
    funext q
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, jacOn, weightForm_apply, map_sum, map_smul, mul_comm,
      mul_left_comm, mul_assoc]
  rw [h]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  fun_prop

/-- If the fully open extension is injective, the determinants of `jacOn` at two points with
positive rates and weights do not have opposite signs. -/
private theorem det_jacOn_mul_nonneg [Fintype S] [DecidableEq S] [Fintype ρ]
    {N : ReactionNetwork S ρ} (hopen : IsInjective (fullyOpen N)) {κ₁ κ₂ : ρ → ℝ}
    {u₁ u₂ : S → ℝ} (hκ₁ : ∀ r, 0 < κ₁ r) (hκ₂ : ∀ r, 0 < κ₂ r) (hu₁ : ∀ s, 0 < u₁ s)
    (hu₂ : ∀ s, 0 < u₂ s) :
    0 ≤ LinearMap.det (jacOn N κ₁ u₁) * LinearMap.det (jacOn N κ₂ u₂) := by
  set Ψ := fun q : (ρ → ℝ) × (S → ℝ) × ℝ =>
    LinearMap.det (jacOn N q.1 q.2.1 - q.2.2 • outflowOn N) with hΨ
  have hcont : Continuous Ψ := continuous_det_jacOn_sub N
  have hpos : ∀ t, 0 < t → 0 < Ψ (κ₁, u₁, t) * Ψ (κ₂, u₂, t) := by
    intro t ht
    let g : ℝ → ℝ := fun l =>
      Ψ (fun r => (1 - l) * κ₁ r + l * κ₂ r, fun s => (1 - l) * u₁ s + l * u₂ s, t)
    have hg : Continuous g := hcont.comp (by fun_prop)
    have hne : ∀ l ∈ Set.Icc (0 : ℝ) 1, g l ≠ 0 := by
      rintro l ⟨hl0, hl1⟩
      have hseg : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - l) * x + l * y := fun x y hx hy => by
        have := convex_Ioi (0 : ℝ) hx hy (sub_nonneg.mpr hl1) hl0 (by ring)
        simpa [smul_eq_mul] using this
      exact det_jacOn_sub_ne_zero hopen (fun r => hseg _ _ (hκ₁ r) (hκ₂ r))
        (fun s => hseg _ _ (hu₁ s) (hu₂ s)) ht
    have hg0 : g 0 = Ψ (κ₁, u₁, t) := by simp [g]
    have hg1 : g 1 = Ψ (κ₂, u₂, t) := by simp [g]
    rw [← hg0, ← hg1]
    by_contra! hneg
    obtain ⟨l, hl, hgl⟩ := intermediate_value_uIcc (a := 0) (b := 1) hg.continuousOn
      (Set.mem_uIcc.mpr ((mul_nonpos_iff.mp hneg).symm.imp_right And.symm))
    exact hne l (by rwa [Set.uIcc_of_le zero_le_one] at hl) hgl
  have hlim : Filter.Tendsto (fun t : ℝ => Ψ (κ₁, u₁, t) * Ψ (κ₂, u₂, t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Ψ (κ₁, u₁, 0) * Ψ (κ₂, u₂, 0))) := by
    have : Continuous fun t : ℝ => Ψ (κ₁, u₁, t) * Ψ (κ₂, u₂, t) :=
      (hcont.comp (by fun_prop)).mul (hcont.comp (by fun_prop))
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => (hpos t ht).le)
  have e : ∀ (κ : ρ → ℝ) (u : S → ℝ), jacOn N κ u - (0 : ℝ) • outflowOn N = jacOn N κ u :=
    fun _ _ => LinearMap.ext fun v => by simp
  simpa only [Ψ, e] using h

/-- The determinant of a rank-one perturbation `A + t • (ℓ.smulRight w)` is affine in `t`. -/
private theorem det_add_smul_smulRight {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) (w : V) :
    ∃ p q : ℝ, ∀ t : ℝ, LinearMap.det (A + t • ℓ.smulRight w) = p + q * t := by
  let b := Module.finBasis ℝ V
  let B := LinearMap.toMatrix b b A
  refine ⟨B.det, (B + Matrix.vecMulVec (b.repr w) (ℓ ∘ b)).det - B.det, fun t => ?_⟩
  rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_smulRight,
    Matrix.det_add_smul_vecMulVec]
  ring

/-- `jacOn` is affine in each rate, with a rank-one coefficient. -/
private theorem jacOn_update_rate [Fintype S] [Fintype ρ] [DecidableEq ρ]
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (u : S → ℝ) (r : ρ) (x : ℝ) :
    jacOn N (Function.update κ r x) u = jacOn N (Function.update κ r 0) u +
      x • (weightForm N (N.src r) u).smulRight (reactionVec N r) := by
  simp only [jacOn]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  simp only [Function.update_self, zero_smul, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r' hr' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr'),
    Function.update_of_ne (Finset.ne_of_mem_erase hr')]

/-- The evaluation `v ↦ v_k` on the stoichiometric subspace. -/
private def coordOn (N : ReactionNetwork S ρ) (k : S) : N.stoichiometricSubspace →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) k ∘ₗ N.stoichiometricSubspace.subtype

/-- `jacOn` is affine in each weight, with a rank-one coefficient. -/
private theorem jacOn_update_weight [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (u : S → ℝ) (k : S) (x : ℝ) :
    jacOn N κ (Function.update u k x) = jacOn N κ (Function.update u k 0) +
      x • (coordOn N k).smulRight (∑ r, (κ r * N.src r k) • reactionVec N r) := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [LinearMap.add_apply, Submodule.coe_add, coe_jacOn_apply, coe_jacOn_apply,
    LinearMap.smul_apply, Submodule.coe_smul, LinearMap.smulRight_apply, Submodule.coe_smul,
    Submodule.coe_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [coordOn, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.coe_proj, Function.eval, Submodule.coe_smul, reactionVec, smul_smul, ← add_smul]
  congr 1
  have hsplit : ∀ w : S → ℝ, ∑ t, (N.src r t : ℝ) * w t * (v : S → ℝ) t =
      ∑ t ∈ Finset.univ.erase k, (N.src r t : ℝ) * w t * (v : S → ℝ) t +
        (N.src r k : ℝ) * w k * (v : S → ℝ) k := fun w => by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  rw [hsplit, hsplit, Function.update_self, Function.update_self]
  have hrest : ∑ t ∈ Finset.univ.erase k, (N.src r t : ℝ) * Function.update u k x t *
      (v : S → ℝ) t = ∑ t ∈ Finset.univ.erase k, (N.src r t : ℝ) *
        Function.update u k 0 t * (v : S → ℝ) t :=
    Finset.sum_congr rfl fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht),
        Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  rw [hrest]
  ring

/-- The determinant of `jacOn` is affine in each rate. -/
private theorem det_jacOn_update_rate [Fintype S] [Fintype ρ] [DecidableEq ρ]
    (N : ReactionNetwork S ρ) (u : S → ℝ) (κ : ρ → ℝ) (r : ρ) :
    ∃ p q : ℝ, ∀ t, LinearMap.det (jacOn N (Function.update κ r t) u) = p + q * t := by
  obtain ⟨p, q, h⟩ := det_add_smul_smulRight (jacOn N (Function.update κ r 0) u)
    (weightForm N (N.src r) u) (reactionVec N r)
  exact ⟨p, q, fun t => by rw [jacOn_update_rate, h]⟩

/-- The determinant of `jacOn` is affine in each weight. -/
private theorem det_jacOn_update_weight [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (u : S → ℝ) (k : S) :
    ∃ p q : ℝ, ∀ t, LinearMap.det (jacOn N κ (Function.update u k t)) = p + q * t := by
  obtain ⟨p, q, h⟩ := det_add_smul_smulRight (jacOn N κ (Function.update u k 0)) (coordOn N k)
    (∑ r, (κ r * N.src r k) • reactionVec N r)
  exact ⟨p, q, fun t => by rw [jacOn_update_weight, h]⟩

/-- A function that is affine in each coordinate, nonnegative on the positive orthant and zero at
one of its points vanishes on the whole positive orthant. -/
private theorem eq_zero_of_affine_of_nonneg {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (haff : ∀ x i, ∃ p q : ℝ, ∀ t, F (Function.update x i t) = p + q * t)
    (hnn : ∀ x, (∀ i, 0 < x i) → 0 ≤ F x) {x₀ : ι → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (h0 : F x₀ = 0)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) : F x = 0 := by
  cases nonempty_fintype ι
  suffices h : ∀ T : Finset ι, F (T.piecewise x x₀) = 0 by simpa using h Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simpa using h0
  | insert i T _ ih =>
    have hz : ∀ j, 0 < T.piecewise x x₀ j := fun j =>
      T.piecewise_cases x x₀ (fun y : ℝ => 0 < y) (hx j) (hx₀ j)
    obtain ⟨p, q, hpq⟩ := haff (T.piecewise x x₀) i
    have hnn' : ∀ t, 0 < t → 0 ≤ p + q * t := fun t ht => by
      rw [← hpq]
      refine hnn _ fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · simpa using ht
      · simpa [hj] using hz j
    have hzero : p + q * T.piecewise x x₀ i = 0 := by rw [← hpq, Function.update_eq_self, ih]
    have h1 := hnn' (2 * T.piecewise x x₀ i) (by linarith [hz i])
    have h2 := hnn' (T.piecewise x x₀ i / 2) (by linarith [hz i])
    have hq : q = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (hz i).ne'
    rw [Finset.piecewise_insert, hpq]
    simpa [hq] using hzero

/-- For a map `A` with values in the stoichiometric subspace, `det (A - outflowDiag N)` is `(-1)^d`
times the determinant of its restriction `B` to that subspace, `d` being the codimension. -/
private theorem det_sub_outflowDiag [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (A : (S → ℝ) →ₗ[ℝ] (S → ℝ))
    (hA : ∀ v, A v ∈ N.stoichiometricSubspace)
    (B : N.stoichiometricSubspace →ₗ[ℝ] N.stoichiometricSubspace)
    (hB : ∀ v : N.stoichiometricSubspace, (B v : S → ℝ) = A v - outflowDiag N v) :
    LinearMap.det (A - outflowDiag N) =
      (-1) ^ (Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace) * LinearMap.det B := by
  have he : N.stoichiometricSubspace ≤ N.stoichiometricSubspace.comap (A - outflowDiag N) :=
    fun v hv => Submodule.sub_mem _ (hA v) (outflowDiag_mem N hv)
  rw [LinearMap.det_eq_det_mul_det N.stoichiometricSubspace _ he]
  have hres : (A - outflowDiag N).restrict he = B :=
    LinearMap.ext fun v => Subtype.ext (by rw [LinearMap.coe_restrict_apply, hB]; rfl)
  have hq : N.stoichiometricSubspace.mapQ N.stoichiometricSubspace (A - outflowDiag N) he =
      (-1 : ℝ) • LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have := Submodule.add_mem _ (hA v) (sub_outflowDiag_mem N v)
    convert this using 1
    simp only [LinearMap.sub_apply, neg_smul, one_smul, sub_neg_eq_add]
    abel
  rw [hres, hq, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hfin := Submodule.finrank_quotient_add_finrank N.stoichiometricSubspace
  rw [Module.finrank_fintype_fun_eq_card] at hfin
  rw [show Module.finrank ℝ ((S → ℝ) ⧸ N.stoichiometricSubspace) =
    Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace by omega]
  ring

/-- **The Jacobian determinant of the fully open extension as a polynomial.** Let $N$ be a reaction
network with a finite set $S$ of species and finitely many reactions $r$, $y_r \to y'_r$, let $O(N)$
be the set of species without an outflow reaction $S_i \to 0$ in $N$, and let $N^o$ be its fully
open extension, with an outflow reaction $S_i \to 0$ added for each $i \in O(N)$. For real rate
constants $\kappa = (\kappa_r)_r$ let $g_{\kappa^o}$ be the mass-action field of $N^o$ with rate
constants $\kappa$ on the reactions of $N$ and $1$ on the added outflow reactions,
$g_{\kappa^o}(x) = \sum_r \kappa_r\, x^{y_r} (y'_r - y_r) - \sum_{i \in O(N)} x_i e_i$, where
$x^y = \prod_{i \in S} x_i^{y_i}$ and $e_i$ is the $i$-th standard basis vector. Then for every
$c \in \mathbb{R}^S_{>0}$ the value at $\kappa$ of the determinant of the $S \times S$ matrix whose
$(i, j)$ entry is $\sum_r \kappa_r\, c^{y_r} (y_{r,j} / c_j)(y'_{r,i} - y_{r,i})$, minus $1$ when
$i = j$ and $i \in O(N)$, is $\det J_c(g_{\kappa^o})$, the Jacobian determinant of $g_{\kappa^o}$ at
$c$.

Source: derived here, for the function $g_{\kappa^o}$ of [E. Feliu and C. Wiuf, *Preclusion of
switch behavior in reaction networks with mass-action kinetics* (arXiv:1109.5149v3, §7,
p. 17)][feliu2011preclusion], which is defined there for closed networks whose reactions form a
finite set without reactions $y \to y$ (Definition 2.1, p. 3). -/
theorem eval_openJacobianDet [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) (k : ρ → ℝ) :
    MvPolynomial.eval k (openJacobianDet N c) =
      LinearMap.det (fderiv ℝ ((fullyOpen N).massActionField (Sum.elim k fun _ => 1))
        c).toLinearMap := by
  rw [openJacobianDet, RingHom.map_det, ← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderiv_fullyOpen_apply N k 1 hc,
    fderiv_massActionField_apply N k hc]
  simp only [map_prod, map_sub, map_natCast, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.eval_C,
    MonoidWithZeroHom.map_ite_one_zero, ReactionNetwork.rate, Pi.single_apply, mul_ite, mul_one,
    mul_zero, outflowDiag, LinearMap.coe_mk, AddHom.coe_mk, one_smul, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · by_cases h1 : i = j <;> by_cases h2 : i ∈ missingOutflows N <;> simp [h1, h2]

/-- The degree-`s` part of `openJacobianDet`, `s` the dimension of the stoichiometric subspace,
evaluates to `(-1)^d` times the determinant of `jacOn`, `d` being the codimension. -/
private theorem eval_homogeneousComponent_openJacobianDet [Fintype S] [DecidableEq S]
    [Fintype ρ] (N : ReactionNetwork S ρ) {c : S → ℝ} (hc : ∀ s, 0 < c s) (k : ρ → ℝ) :
    MvPolynomial.eval k (MvPolynomial.homogeneousComponent
        (Module.finrank ℝ N.stoichiometricSubspace) (openJacobianDet N c)) =
      (-1) ^ (Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace) *
        LinearMap.det (jacOn N (fun r => N.rate k c r) fun s => (c s)⁻¹) := by
  set P := openJacobianDet N c with hP
  set n := Module.finrank ℝ N.stoichiometricSubspace with hn
  set d := Fintype.card S - n with hd
  set J := jacOn N (fun r => N.rate k c r) fun s => (c s)⁻¹ with hJ
  have hray : ∀ t : ℝ, MvPolynomial.eval (t • k) P =
      (-1) ^ d * LinearMap.det (t • J - outflowOn N) := by
    intro t
    rw [hP, eval_openJacobianDet N hc]
    have hA : ∀ v, (t • (fderiv ℝ (N.massActionField k) c).toLinearMap) v ∈
        N.stoichiometricSubspace := by
      intro v
      rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, fderiv_massActionField_apply N k hc]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
    have hfd : (fderiv ℝ ((fullyOpen N).massActionField (Sum.elim (t • k) fun _ => 1))
        c).toLinearMap = t • (fderiv ℝ (N.massActionField k) c).toLinearMap - outflowDiag N := by
      refine LinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.coe_coe, fderiv_fullyOpen_apply N (t • k) 1 hc,
        fderiv_massActionField_smul_apply N k t hc, one_smul]
      rfl
    rw [hfd, det_sub_outflowDiag N _ hA (t • J - outflowOn N)]
    intro v
    rw [LinearMap.sub_apply, Submodule.coe_sub, LinearMap.smul_apply, Submodule.coe_smul,
      hJ, ← fderiv_apply_eq_jacOn N k hc v]
    rfl
  let b := Module.finBasis ℝ N.stoichiometricSubspace
  let MJ := LinearMap.toMatrix b b J
  let ME := LinearMap.toMatrix b b (outflowOn N)
  let Q : Polynomial ℝ := Matrix.det ((Polynomial.X : Polynomial ℝ) • MJ.map Polynomial.C +
    (-ME).map Polynomial.C)
  have hQ : ∀ t, Q.eval t = LinearMap.det (t • J - outflowOn N) := by
    intro t
    have e : ∀ i j, LinearMap.toMatrix b b (t • J - outflowOn N) i j = t * MJ i j - ME i j := by
      intro i j
      simp only [MJ, ME, LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rw [e]
    simp [sub_eq_add_neg]
    ring
  let p1 : Polynomial ℝ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval k (MvPolynomial.homogeneousComponent i P)) * Polynomial.X ^ i
  have hp1 : ∀ t, p1.eval t = MvPolynomial.eval (t • k) P := by
    intro t
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    simp only [p1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(MvPolynomial.homogeneousComponent_isHomogeneous i P).eval_smul, mul_comm]
  have hpoly : p1 = Polynomial.C ((-1) ^ d) * Q := Polynomial.funext fun t => by
    rw [hp1, hray, Polynomial.eval_mul, Polynomial.eval_C, hQ]
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff n) hpoly
  simp only [Polynomial.coeff_C_mul] at hcoeff
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have htop : Q.coeff n = LinearMap.det J := by
    have h := Polynomial.coeff_det_X_add_C_card MJ (-ME)
    rw [Fintype.card_fin] at h
    rw [h, LinearMap.det_toMatrix]
  rw [htop] at hcoeff
  rw [← hcoeff]
  simp only [p1, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

/-- A function affine in each of finitely many coordinates that vanishes at every point whose `i`-th
coordinate is `a i` or `b i` for each `i` vanishes at every `y` with `y i = a i` whenever
`a i = b i`. -/
private theorem eq_zero_of_affine_of_eq_zero_on_pairs {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (haff : ∀ x i, ∃ p q : ℝ, ∀ t, F (Function.update x i t) = p + q * t)
    (a b : ι → ℝ) (hab : ∀ z : ι → ℝ, (∀ i, z i = a i ∨ z i = b i) → F z = 0) {y : ι → ℝ}
    (hy : ∀ i, a i = b i → y i = a i) : F y = 0 := by
  cases nonempty_fintype ι
  suffices h : ∀ (T : Finset ι) (z : ι → ℝ), (∀ i ∉ T, z i = a i ∨ z i = b i) →
      (∀ i, a i = b i → z i = a i) → F z = 0 from h Finset.univ y (by simp) hy
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun z hz _ => hab z fun i => hz i (Finset.notMem_empty i)
  | insert i T _ ih =>
    intro z hz hz'
    obtain ⟨p, q, hpq⟩ := haff z i
    have hval : ∀ t, t = a i ∨ t = b i → p + q * t = 0 := fun t ht => by
      rw [← hpq]
      refine ih _ (fun j hj => ?_) fun j hj => ?_ <;> rcases eq_or_ne j i with rfl | hji
      · simpa using ht
      · simpa [hji] using hz j (by simp [hji, hj])
      · simpa [← hj] using ht
      · simpa [hji] using hz' j hj
    have ha := hval _ (Or.inl rfl)
    rw [← Function.update_eq_self i z, hpq]
    rcases eq_or_ne (a i) (b i) with h | h
    · rwa [hz' i h]
    · have hq : q = 0 := (mul_eq_zero.mp (by linarith [hval _ (Or.inr rfl)] :
        q * (a i - b i) = 0)).resolve_right (sub_ne_zero.mpr h)
      simpa [hq] using ha

/-- A function affine in each of finitely many coordinates and zero on the positive orthant is zero
everywhere. -/
private theorem eq_zero_of_affine_of_eq_zero_on_pos {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (haff : ∀ x i, ∃ p q : ℝ, ∀ t, F (Function.update x i t) = p + q * t)
    (hpos : ∀ x, (∀ i, 0 < x i) → F x = 0) (x : ι → ℝ) : F x = 0 :=
  eq_zero_of_affine_of_eq_zero_on_pairs haff (fun _ => 1) (fun _ => 2)
    (fun z hz => hpos z fun i => by rcases hz i with h | h <;> norm_num [h]) (by norm_num)

/-- A function affine in each of finitely many coordinates that vanishes at the indicator vectors of
all proper subsets of a finite set `A` of coordinates is, on vectors supported in `A`, its value at
the indicator of `A` times the product of the coordinates in `A`. -/
private theorem eq_mul_prod_of_affine {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (haff : ∀ x i, ∃ p q : ℝ, ∀ t, F (Function.update x i t) = p + q * t)
    {A : Finset ι} (h01 : ∀ T ⊂ A, F (fun i => if i ∈ T then 1 else 0) = 0) (x : ι → ℝ) :
    F (A.piecewise x 0) = F (fun i => if i ∈ A then 1 else 0) * ∏ i ∈ A, x i := by
  refine sub_eq_zero.mp (eq_zero_of_affine_of_eq_zero_on_pairs (y := x) (F := fun x =>
    F (A.piecewise x 0) - F (fun i => if i ∈ A then 1 else 0) * ∏ i ∈ A, x i)
    (fun x i => ?_) 0 1 (fun z hz => ?_) (by simp))
  · by_cases hi : i ∈ A
    · obtain ⟨p, q, hpq⟩ := haff (A.piecewise x 0) i
      refine ⟨p, q - F (fun i => if i ∈ A then 1 else 0) * ∏ j ∈ A \ {i}, x j, fun t => ?_⟩
      have h : A.piecewise (Function.update x i t) 0 = Function.update (A.piecewise x 0) i t := by
        simp [Finset.update_piecewise_of_mem _ _ _ hi]
      rw [h, hpq, Finset.prod_update_of_mem hi]
      ring
    · refine ⟨F (A.piecewise x 0) - F (fun i => if i ∈ A then 1 else 0) * ∏ i ∈ A, x i, 0,
        fun t => ?_⟩
      rw [zero_mul, add_zero, Finset.prod_update_of_notMem hi, A.piecewise_congr
        (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) t x) fun _ _ => rfl]
  · have hz1 : A.piecewise z 0 = fun i => if i ∈ A.filter (z · = 1) then 1 else 0 := by
      funext i
      rcases hz i with h | h <;> by_cases hi : i ∈ A <;> simp [h, hi]
    by_cases hA : ∀ i ∈ A, z i = 1
    · simp only [hz1, Finset.filter_true_of_mem hA, Finset.prod_congr rfl hA, Finset.prod_const_one,
        mul_one, sub_self]
    · push Not at hA
      obtain ⟨i, hi, hzi⟩ := hA
      simp only [hz1, h01 _ (Finset.filter_ssubset (p := (z · = 1)).mpr ⟨i, hi, hzi⟩),
        Finset.prod_eq_zero hi ((hz i).resolve_right hzi), mul_zero, sub_self]

/-- A function of finitely many coordinates that is affine in each of them and homogeneous of degree
`n` and that does not vanish identically is nonzero at the indicator vector of some set of `n`
coordinates. -/
private theorem exists_card_eq_of_affine_of_homogeneous {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {n : ℕ}
    (haff : ∀ x i, ∃ p q : ℝ, ∀ t, F (Function.update x i t) = p + q * t)
    (hhom : ∀ (t : ℝ) x, F (t • x) = t ^ n * F x) {x₀ : ι → ℝ} (hx₀ : F x₀ ≠ 0) :
    ∃ T : Finset ι, T.card = n ∧ F (fun i => if i ∈ T then 1 else 0) ≠ 0 := by
  cases nonempty_fintype ι
  have hex : ∃ T : Finset ι, F (fun i => if i ∈ T then 1 else 0) ≠ 0 := by
    by_contra! h
    refine hx₀ (eq_zero_of_affine_of_eq_zero_on_pairs haff 0 1 (fun z hz => ?_) (by simp))
    convert h (Finset.univ.filter (z · = 1)) using 2
    funext i
    rcases hz i with h | h <;> simp [h]
  obtain ⟨T, hT⟩ := exists_minimal_of_wellFoundedLT _ hex
  refine ⟨T, ?_, hT.prop⟩
  have h2 := eq_mul_prod_of_affine haff (fun T' hT' => not_not.mp (hT.not_prop_of_lt hT'))
    (fun _ => 2)
  have h3 := hhom 2 (fun i => if i ∈ T then 1 else 0)
  have h4 : (2 : ℝ) • (fun i => if i ∈ T then (1 : ℝ) else 0) = T.piecewise (fun _ => 2) 0 := by
    funext i
    by_cases hi : i ∈ T <;> simp [hi]
  rw [h4, h2, Finset.prod_const, mul_comm] at h3
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast mul_right_cancel₀ hT.prop h3)

/-- The projected condition with reactions of `N`: the condition of `projectedNetwork` holds if and
only if it holds for `s` reactions of `N` with the coordinates of `I` forgotten. -/
private theorem exists_projectedReactions_iff [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (I : Finset S) (n : ℕ) :
    (∃ t : Fin n → projectedReactions N I,
      LinearIndependent ℝ (fun j i => ((projectedNetwork N I).src (t j) i : ℝ) -
        (projectedNetwork N I).prod (t j) i) ∧
      LinearIndependent ℝ (fun j i => ((projectedNetwork N I).src (t j) i : ℝ))) ↔
    ∃ r : Fin n → ρ,
      LinearIndependent ℝ (fun j (i : {i // i ∉ I}) => (N.src (r j) i : ℝ) - N.prod (r j) i) ∧
      LinearIndependent ℝ (fun j (i : {i // i ∉ I}) => (N.src (r j) i : ℝ)) := by
  constructor
  · rintro ⟨t, h1, h2⟩
    have hmem : ∀ j, ∃ r, ((fun i : {i // i ∉ I} => N.src r i), fun i : {i // i ∉ I} =>
        N.prod r i) = (t j).1 := fun j => by
      have h := (t j).2
      simp only [projectedReactions, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
        true_and] at h
      exact h.2
    choose r hr using hmem
    refine ⟨r, ?_, ?_⟩
    · convert h1 using 2 with j
      funext i
      simp [projectedNetwork, ← hr j]
    · convert h2 using 2 with j
      funext i
      simp [projectedNetwork, ← hr j]
  · rintro ⟨r, h1, h2⟩
    have hmem : ∀ j, ((fun i : {i // i ∉ I} => N.src (r j) i), fun i : {i // i ∉ I} =>
        N.prod (r j) i) ∈ projectedReactions N I := fun j => by
      simp only [projectedReactions]
      refine Finset.mem_erase.mpr ⟨fun h => h1.ne_zero j ?_, Finset.mem_image.mpr
        ⟨r j, Finset.mem_univ _, rfl⟩⟩
      funext i
      have h₁ := congrFun (congrArg Prod.fst h) i
      have h₂ := congrFun (congrArg Prod.snd h) i
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h₁ h₂
      simp [h₁, h₂]
    exact ⟨fun j => ⟨_, hmem j⟩, by simpa [projectedNetwork] using h1,
      by simpa [projectedNetwork] using h2⟩

/-- Let `I` be a set of `n - s` species, and let `r` list `s` distinct reactions of `N`, `n` being
the number of species and `s` the dimension of the stoichiometric subspace. The map `jacOn` at the
indicator rates of these reactions and the indicator weights of the species outside `I` is
invertible if and only if these reactions have linearly independent reaction vectors and linearly
independent reactant complexes once the coordinates in `I` are forgotten. -/
private theorem det_jacOn_indicator_ne_zero_iff [Fintype S] [DecidableEq S] [Fintype ρ]
    [DecidableEq ρ] (N : ReactionNetwork S ρ) {I : Finset S}
    (hI : I.card = Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace)
    {r : Fin (Module.finrank ℝ N.stoichiometricSubspace) → ρ} (hr : Function.Injective r) :
    LinearMap.det (jacOn N (fun x => if x ∈ Finset.univ.image r then 1 else 0)
      (fun i => if i ∈ I then 0 else 1)) ≠ 0 ↔
      LinearIndependent ℝ (fun j (i : {i // i ∉ I}) => (N.src (r j) i : ℝ) - N.prod (r j) i) ∧
      LinearIndependent ℝ (fun j (i : {i // i ∉ I}) => (N.src (r j) i : ℝ)) := by
  have hcard : Fintype.card {i // i ∉ I} = Module.finrank ℝ N.stoichiometricSubspace := by
    have := (Submodule.finrank_le N.stoichiometricSubspace).trans_eq
      (Module.finrank_fintype_fun_eq_card ℝ)
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let b := Module.finBasis ℝ N.stoichiometricSubspace
  have hli : ∀ f : Fin (Module.finrank ℝ N.stoichiometricSubspace) → {i // i ∉ I} → ℝ,
      LinearIndependent ℝ f ↔ (Matrix.of fun j l => f j (e l)).det ≠ 0 := fun f => by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_row_iff_isUnit]
    exact (LinearMap.linearIndependent_iff (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap
      (LinearEquiv.ker _)).symm
  -- the matrices of the reaction vectors, of the reactant complexes and of the restriction
  let R := Matrix.of fun l j => b.repr (reactionVec N (r j)) l
  let Y := Matrix.of fun j l => (N.src (r j) (e l) : ℝ)
  let Q := Matrix.of fun i l => (b l : S → ℝ) (e i)
  have hJ : LinearMap.toMatrix b b (jacOn N (fun x => if x ∈ Finset.univ.image r then 1 else 0)
      (fun i => if i ∈ I then 0 else 1)) = R * (Y * Q) := by
    ext l m
    have hw : ∀ j, weightForm N (N.src (r j)) (fun i => if i ∈ I then 0 else 1) (b m) =
        (Y * Q) j m := fun j => by
      change _ = ∑ l, (N.src (r j) (e l) : ℝ) * (b m : S → ℝ) (e l)
      rw [weightForm_apply, e.sum_comp
        (fun i : {i // i ∉ I} => (N.src (r j) i : ℝ) * (b m : S → ℝ) i),
        ← Finset.sum_subtype (Finset.univ.filter (· ∉ I)) (by simp)
          (fun i => (N.src (r j) i : ℝ) * (b m : S → ℝ) i), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I <;> simp [hi]
    rw [LinearMap.toMatrix_apply, Matrix.mul_apply]
    simp only [← hw, jacOn, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_image hr.injOn, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hW : (Matrix.of fun j l => (N.src (r j) (e l) : ℝ) - N.prod (r j) (e l)) =
      -(Q * R).transpose := by
    ext j l
    have h := congrArg (fun v : N.stoichiometricSubspace => (v : S → ℝ) (e l))
      (b.sum_repr (reactionVec N (r j)))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      reactionVec] at h
    simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.mul_apply, Q, R,
      reactionVec, mul_comm ((b _ : S → ℝ) _), h, neg_sub]
  rw [hli, hli, hW, ← LinearMap.det_toMatrix b, hJ]
  simp only [Matrix.det_neg, Matrix.det_transpose, Matrix.det_mul, mul_ne_zero_iff]
  have : ((-1 : ℝ) ^ Fintype.card (Fin (Module.finrank ℝ N.stoichiometricSubspace))) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  tauto

/-- The determinant of `jacOn` is homogeneous of degree `dim Γ` in the rates. -/
private theorem det_jacOn_smul_rate [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (κ : ρ → ℝ) (u : S → ℝ) (t : ℝ) :
    LinearMap.det (jacOn N (t • κ) u) =
      t ^ Module.finrank ℝ N.stoichiometricSubspace * LinearMap.det (jacOn N κ u) := by
  have h : jacOn N (t • κ) u = t • jacOn N κ u := by
    simp only [jacOn, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  rw [h, LinearMap.det_smul]

/-- The determinant of `jacOn` is homogeneous of degree `dim Γ` in the weights. -/
private theorem det_jacOn_smul_weight [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (κ : ρ → ℝ) (u : S → ℝ) (t : ℝ) :
    LinearMap.det (jacOn N κ (t • u)) =
      t ^ Module.finrank ℝ N.stoichiometricSubspace * LinearMap.det (jacOn N κ u) := by
  have h : jacOn N κ (t • u) = t • jacOn N κ u := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [LinearMap.smul_apply, Submodule.coe_smul, coe_jacOn_apply, coe_jacOn_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h, LinearMap.det_smul]

/-- An invertible `jacOn` at some rates and weights yields `s` reactions with linearly independent
reaction vectors and reactant complexes once the coordinates of `n - s` species are forgotten. -/
private theorem exists_independent_of_det_jacOn_ne_zero [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {κ₀ : ρ → ℝ} {u₀ : S → ℝ}
    (h₀ : LinearMap.det (jacOn N κ₀ u₀) ≠ 0) :
    ∃ I : Finset S, I.card = Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace ∧
      ∃ r : Fin (Module.finrank ℝ N.stoichiometricSubspace) → ρ,
        LinearIndependent ℝ (fun j (i : {i // i ∉ I}) => (N.src (r j) i : ℝ) - N.prod (r j) i) ∧
        LinearIndependent ℝ (fun j (i : {i // i ∉ I}) => (N.src (r j) i : ℝ)) := by
  classical
  obtain ⟨R, hR, hRdet⟩ := exists_card_eq_of_affine_of_homogeneous
    (F := fun κ => LinearMap.det (jacOn N κ u₀)) (det_jacOn_update_rate N u₀)
    (fun t x => det_jacOn_smul_rate N x u₀ t) h₀
  obtain ⟨K, hK, hKdet⟩ := exists_card_eq_of_affine_of_homogeneous
    (F := fun u => LinearMap.det (jacOn N (fun x => if x ∈ R then 1 else 0) u))
    (det_jacOn_update_weight N _) (fun t x => det_jacOn_smul_weight N _ x t) hRdet
  let e := (R.equivFinOfCardEq hR).symm
  have himage : Finset.univ.image (fun j => (e j : ρ)) = R := by
    ext x
    simpa using ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hI : Kᶜ.card = Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace := by
    rw [Finset.card_compl, hK]
  refine ⟨Kᶜ, hI, fun j => e j, (det_jacOn_indicator_ne_zero_iff N hI
    (Subtype.val_injective.comp e.injective)).mp ?_⟩
  simpa only [Function.comp_def, himage, Finset.mem_compl, ite_not] using hKdet

/-- An invertible `jacOn` at some real rates and weights is invertible at some positive ones. -/
private theorem exists_pos_det_jacOn_ne_zero [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {κ₀ : ρ → ℝ} {u₀ : S → ℝ}
    (h₀ : LinearMap.det (jacOn N κ₀ u₀) ≠ 0) :
    ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ u : S → ℝ, (∀ s, 0 < u s) ∧
      LinearMap.det (jacOn N κ u) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  exact h₀ (eq_zero_of_affine_of_eq_zero_on_pos (det_jacOn_update_weight N κ₀) (fun u hu =>
    eq_zero_of_affine_of_eq_zero_on_pos (det_jacOn_update_rate N u) (fun κ hκ => h κ hκ u hu) κ₀)
    u₀)

/-- An invertible `jacOn` at positive rates and weights is the Jacobian condition at some positive
rate constants and concentrations. -/
private theorem exists_ker_inf_eq_bot_of_det_jacOn_ne_zero [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {κ : ρ → ℝ} {u : S → ℝ} (hκ : ∀ r, 0 < κ r) (hu : ∀ s, 0 < u s)
    (h : LinearMap.det (jacOn N κ u) ≠ 0) :
    ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∃ c : S → ℝ, (∀ s, 0 < c s) ∧
      LinearMap.ker (fderiv ℝ (N.massActionField k) c).toLinearMap ⊓
        N.stoichiometricSubspace = ⊥ := by
  have hc : ∀ s, 0 < (u s)⁻¹ := fun s => inv_pos.mpr (hu s)
  have hprod : ∀ r, 0 < ∏ s, (u s)⁻¹ ^ N.src r s := fun r =>
    Finset.prod_pos fun s _ => pow_pos (hc s) _
  refine ⟨fun r => κ r / ∏ s, (u s)⁻¹ ^ N.src r s, fun r => div_pos (hκ r) (hprod r),
    fun s => (u s)⁻¹, hc, ?_⟩
  rw [ker_inf_eq_bot_iff_det_ne_zero N _ hc, rate_div_prod N κ hc]
  simpa only [inv_inv] using h


/-- **Injectivity from a single point, when the fully open extension is injective.** Let $N$ be a
reaction network with a finite set $S$ of species and finitely many reactions $y \to y'$, with
stoichiometric subspace $\Gamma$ (the span of the reaction vectors $y' - y$) and mass-action species
formation rate $f_\kappa(c) = \sum_{y \to y'} \kappa_{y \to y'}\, c^y\, (y' - y)$, where
$c^y = \prod_{i \in S} c_i^{y_i}$, for rate constants $\kappa$. Suppose that its fully open
extension $N^o$, obtained by adding an outflow reaction $S_i \to 0$ for each species $i$ without
one, is injective: for all positive rate constants on the reactions of $N^o$, the added outflows
included, the mass-action field of $N^o$ takes different values at any two distinct vectors of
$\mathbb{R}^S_{>0}$ whose difference lies in the stoichiometric subspace of $N^o$. Then $N$ is
injective (for all positive rate constants $\kappa$, $f_\kappa(a) \ne f_\kappa(b)$ for all distinct
$a, b \in \mathbb{R}^S_{>0}$ with $a - b \in \Gamma$) exactly when there exist positive rate
constants $\kappa$ and a vector $c \in \mathbb{R}^S_{>0}$ for which the kernel of the Jacobian
$J_c(f_\kappa)$ meets $\Gamma$ only in $0$.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, Theorem 9.1, (i) ⇔ (iii), p. 22)][feliu2011preclusion], for closed
networks ($\Gamma \ne \mathbb{R}^S$, Definition 3.7, p. 6) whose reactions form a finite set without
reactions $y \to y$ (Definition 2.1, p. 3); the statement for every network given by a finite
indexed family of reactions is derived here. -/
theorem isInjective_iff_exists_ker_fderiv_inf_eq_bot [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hopen : IsInjective (fullyOpen N)) :
    IsInjective N ↔ ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∃ c : S → ℝ, (∀ s, 0 < c s) ∧
      LinearMap.ker (fderiv ℝ (N.massActionField k) c).toLinearMap ⊓
        N.stoichiometricSubspace = ⊥ := by
  classical
  constructor
  · intro hN
    exact ⟨fun _ => 1, fun _ => one_pos, fun _ => 1, fun _ => one_pos,
      (isInjective_iff_ker_fderiv_inf_eq_bot N).mp hN _ (fun _ => one_pos) _ fun _ => one_pos⟩
  · rintro ⟨k₀, hk₀, c₀, hc₀, h₀⟩
    rw [isInjective_iff_ker_fderiv_inf_eq_bot]
    intro k hk c hc
    rw [ker_inf_eq_bot_iff_det_ne_zero N k hc]
    rw [ker_inf_eq_bot_iff_det_ne_zero N k₀ hc₀] at h₀
    have hκ₀ := rate_pos N hk₀ hc₀
    have hu₀ : ∀ s, 0 < (c₀ s)⁻¹ := fun s => inv_pos.mpr (hc₀ s)
    have hu₁ : ∀ s, 0 < (c s)⁻¹ := fun s => inv_pos.mpr (hc s)
    intro hzero
    set ε := LinearMap.det (jacOn N (fun r => N.rate k₀ c₀ r) fun s => (c₀ s)⁻¹)
    have haff : ∀ {f : ℝ → ℝ}, (∃ p q : ℝ, ∀ t, f t = p + q * t) →
        ∃ p q : ℝ, ∀ t, f t * ε = p + q * t := fun ⟨p, q, h⟩ =>
      ⟨p * ε, q * ε, fun t => by rw [h]; ring⟩
    have hstep : LinearMap.det (jacOn N (fun r => N.rate k₀ c₀ r) fun s => (c s)⁻¹) * ε = 0 :=
      eq_zero_of_affine_of_nonneg (F := fun κ => LinearMap.det (jacOn N κ fun s => (c s)⁻¹) * ε)
        (fun κ r => haff (det_jacOn_update_rate N _ κ r))
        (fun κ hκ => det_jacOn_mul_nonneg hopen hκ hκ₀ hu₁ hu₀) (rate_pos N hk hc)
        (by simp only [hzero, zero_mul]) hκ₀
    exact h₀ (mul_self_eq_zero.mp (eq_zero_of_affine_of_nonneg
      (F := fun u => LinearMap.det (jacOn N (fun r => N.rate k₀ c₀ r) u) * ε)
      (fun u i => haff (det_jacOn_update_weight N _ u i))
      (fun u hu => det_jacOn_mul_nonneg hopen hκ₀ hκ₀ hu hu₀) hu₁ hstep hu₀))

/-- **The monomial criterion, when the fully open extension is injective.** Let $N$ be a reaction
network with a finite set $S$ of species and finitely many reactions $r$, $y_r \to y'_r$, with
stoichiometric subspace $\Gamma$ (the span of the reaction vectors $y'_r - y_r$) of dimension $s$
and mass-action species formation rate $f_\kappa(x) = \sum_r \kappa_r\, x^{y_r} (y'_r - y_r)$, where
$x^y = \prod_{i \in S} x_i^{y_i}$, for rate constants $\kappa = (\kappa_r)_r$, and let $O(N)$ be the
set of species without an outflow reaction $S_i \to 0$ in $N$. Suppose that its fully open extension
$N^o$, obtained by adding an outflow reaction $S_i \to 0$ for each $i \in O(N)$, is injective: for
all positive rate constants on the reactions of $N^o$, the added outflows included, the mass-action
field of $N^o$ takes different values at any two distinct vectors of $\mathbb{R}^S_{>0}$ whose
difference lies in the stoichiometric subspace of $N^o$. Let $c \in \mathbb{R}^S_{>0}$. Then $N$ is
injective (for all positive rate constants $\kappa$, $f_\kappa(a) \ne f_\kappa(b)$ for all distinct
$a, b \in \mathbb{R}^S_{>0}$ with $a - b \in \Gamma$) exactly when the Jacobian determinant at $c$
of the species formation rate $g_{\kappa^o}(x) = f_\kappa(x) - \sum_{i \in O(N)} x_i e_i$ of $N^o$
(rate constants $\kappa$ on the reactions of $N$ and $1$ on the added outflow reactions; $e_i$ the
$i$-th standard basis vector), viewed as a polynomial function of $\kappa$, has a monomial of total
degree $s$ with a nonzero coefficient.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, §7, p. 17, and Theorem 9.1, (i) ⇔ (ii), p. 22)][feliu2011preclusion],
for closed networks ($s$ below the number of species, Definition 3.7, p. 6) whose reactions form a
finite set without reactions $y \to y$ (Definition 2.1, p. 3); the statement for every network given
by a finite indexed family of reactions is derived here. -/
theorem isInjective_iff_exists_coeff_openJacobianDet_ne_zero [Fintype S] [DecidableEq S]
    [Fintype ρ] (N : ReactionNetwork S ρ) (hopen : IsInjective (fullyOpen N)) {c : S → ℝ}
    (hc : ∀ s, 0 < c s) :
    IsInjective N ↔ ∃ m : ρ →₀ ℕ, m.degree = Module.finrank ℝ N.stoichiometricSubspace ∧
      (openJacobianDet N c).coeff m ≠ 0 := by
  classical
  have hhc : MvPolynomial.homogeneousComponent (Module.finrank ℝ N.stoichiometricSubspace)
      (openJacobianDet N c) ≠ 0 ↔ ∃ m : ρ →₀ ℕ,
        m.degree = Module.finrank ℝ N.stoichiometricSubspace ∧
          (openJacobianDet N c).coeff m ≠ 0 := by
    rw [MvPolynomial.ne_zero_iff]
    simp only [MvPolynomial.coeff_homogeneousComponent]
    constructor
    · rintro ⟨m, hm⟩
      by_cases h : m.degree = Module.finrank ℝ N.stoichiometricSubspace
      · simp only [h, ite_true] at hm
        exact ⟨m, h, hm⟩
      · simp [h] at hm
    · rintro ⟨m, h, hm⟩
      exact ⟨m, by simpa [h] using hm⟩
  rw [← hhc]
  have hsign : ((-1 : ℝ) ^ (Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  constructor
  · intro hN hzero
    have hJ := (isInjective_iff_ker_fderiv_inf_eq_bot N).mp hN (fun _ => 1) (fun _ => one_pos) c hc
    rw [ker_inf_eq_bot_iff_det_ne_zero N _ hc] at hJ
    have h := eval_homogeneousComponent_openJacobianDet N hc (fun _ => 1)
    rw [hzero, map_zero] at h
    exact hJ ((mul_eq_zero.mp h.symm).resolve_left hsign)
  · intro hne
    obtain ⟨k, hk⟩ : ∃ k : ρ → ℝ, MvPolynomial.eval k (MvPolynomial.homogeneousComponent
        (Module.finrank ℝ N.stoichiometricSubspace) (openJacobianDet N c)) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (MvPolynomial.funext fun k => by simpa using h k)
    rw [eval_homogeneousComponent_openJacobianDet N hc k] at hk
    obtain ⟨κ, hκ, u, hu, hκdet⟩ := exists_pos_det_jacOn_ne_zero N (right_ne_zero_of_mul hk)
    exact (isInjective_iff_exists_ker_fderiv_inf_eq_bot N hopen).mpr
      (exists_ker_inf_eq_bot_of_det_jacOn_ne_zero N hκ hu hκdet)

/-- **The projected-network criterion, when the fully open extension is injective.** Let $N$ be a
reaction network with a set $S$ of $n$ species and finitely many reactions $y \to y'$, with
stoichiometric subspace $\Gamma$ (the span of the reaction vectors $y' - y$) of dimension $s$ and
mass-action species formation rate
$f_\kappa(c) = \sum_{y \to y'} \kappa_{y \to y'}\, c^y\, (y' - y)$, where
$c^y = \prod_{i \in S} c_i^{y_i}$. Suppose that its fully open extension $N^o$, obtained by adding
an outflow reaction $S_i \to 0$ for each species $i$ without one, is injective: for all positive
rate constants on the reactions of $N^o$, the added outflows included, the mass-action field of
$N^o$ takes different values at any two distinct vectors of $\mathbb{R}^S_{>0}$ whose difference
lies in the stoichiometric subspace of $N^o$. Then $N$ is injective (for all positive rate constants
$\kappa$, $f_\kappa(a) \ne f_\kappa(b)$ for all distinct $a, b \in \mathbb{R}^S_{>0}$ with
$a - b \in \Gamma$) exactly when there exist a set $I \subseteq S$ of $n - s$ species and $s$
reactions $y^j \to y'^j$ ($j < s$) of the projected network $N_I$ such that both the vectors
$y^j - y'^j$ and the complexes $y^j$ are linearly independent. Here $N_I$ is the network on the
species outside $I$ whose reactions are the pairs $\pi_I(y) \to \pi_I(y')$ for the reactions
$y \to y'$ of $N$, with $\pi_I$ the projection that forgets the coordinates in $I$, each pair taken
once and the pair $0 \to 0$ left out.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, §8, p. 20, and Theorem 9.1, (i) ⇔ (iv), p. 22)][feliu2011preclusion],
for closed networks ($s < n$, Definition 3.7, p. 6) whose reactions form a finite set without
reactions $y \to y$ (Definition 2.1, p. 3), and with $I$ ranging over the sets of $n - s$ species
without an outflow reaction in $N$; the statement for every network given by a finite indexed family
of reactions and every set $I$ of $n - s$ species is derived here. -/
theorem isInjective_iff_exists_projectedNetwork [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hopen : IsInjective (fullyOpen N)) :
    IsInjective N ↔ ∃ I : Finset S,
      I.card = Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace ∧
      ∃ t : Fin (Module.finrank ℝ N.stoichiometricSubspace) → projectedReactions N I,
        LinearIndependent ℝ (fun j i => ((projectedNetwork N I).src (t j) i : ℝ) -
          (projectedNetwork N I).prod (t j) i) ∧
        LinearIndependent ℝ (fun j i => ((projectedNetwork N I).src (t j) i : ℝ)) := by
  classical
  constructor
  · intro hN
    have hJ := (isInjective_iff_ker_fderiv_inf_eq_bot N).mp hN (fun _ => 1) (fun _ => one_pos)
      (fun _ => 1) fun _ => one_pos
    rw [ker_inf_eq_bot_iff_det_ne_zero N _ fun _ => one_pos] at hJ
    obtain ⟨I, hI, r, h1, h2⟩ := exists_independent_of_det_jacOn_ne_zero N hJ
    exact ⟨I, hI, (exists_projectedReactions_iff N I _).mpr ⟨r, h1, h2⟩⟩
  · rintro ⟨I, hI, ht⟩
    obtain ⟨r, h1, h2⟩ := (exists_projectedReactions_iff N I _).mp ht
    obtain ⟨κ, hκ, u, hu, hdet⟩ :=
      exists_pos_det_jacOn_ne_zero N ((det_jacOn_indicator_ne_zero_iff N hI
        fun j j' h => h1.injective (by simp only [h])).mpr ⟨h1, h2⟩)
    exact (isInjective_iff_exists_ker_fderiv_inf_eq_bot N hopen).mpr
      (exists_ker_inf_eq_bot_of_det_jacOn_ne_zero N hκ hu hdet)

/-- **Injectivity of a closed reaction network from its fully open extension.** Let $N$ be a
reaction network with a set $S$ of $n$ species and finitely many reactions $y \to y'$, let $\Gamma$,
of dimension $s$, be its stoichiometric subspace, the span of the reaction vectors $y' - y$, and for
rate constants $\kappa = (\kappa_{y \to y'})$ let
$f_\kappa(c) = \sum_{y \to y'} \kappa_{y \to y'}\, c^y\, (y' - y)$, where
$c^y = \prod_{i \in S} c_i^{y_i}$, be its mass-action species formation rate. Call $N$ injective if
for all positive $\kappa$ and all distinct $a, b \in \mathbb{R}^S_{>0}$ with $a - b \in \Gamma$ the
values $f_\kappa(a)$ and $f_\kappa(b)$ differ, and call $c \in \mathbb{R}^S$ a degenerate steady
state of $f_\kappa$ if $f_\kappa(c) = 0$ and the kernel of the Jacobian $J_c(f_\kappa)$ contains a
nonzero vector of $\Gamma$. Then:

1. for injective $N$ and positive $\kappa$, two vectors $a, b \in \mathbb{R}^S_{>0}$ at which
   $f_\kappa$ vanishes and with $a - b \in \Gamma$ are equal;
2. injectivity of $N$ is equivalent to the kernel of $J_c(f_\kappa)$ meeting $\Gamma$ only in $0$
   for all positive $\kappa$ and all $c \in \mathbb{R}^S_{>0}$;
3. for injective $N$ and positive $\kappa$, no $c \in \mathbb{R}^S_{>0}$ is a degenerate steady
   state of $f_\kappa$.

Suppose moreover that $N$ is closed, $\Gamma \ne \mathbb{R}^S$. Let $O(N)$ be the set of species
without an outflow reaction $S_i \to 0$ in $N$, write $N^o$ for the fully open extension of $N$,
obtained by adding an outflow reaction $S_i \to 0$ for each $i \in O(N)$, and for rate constants
$\kappa$ of $N$ let $g_{\kappa^o}(x) = f_\kappa(x) - \sum_{i \in O(N)} x_i e_i$, with $e_i$ the
$i$-th standard basis vector, be the species formation rate of $N^o$ with rate constant $1$ on each
added outflow reaction. When $N^o$ is injective:

* for every $c \in \mathbb{R}^S_{>0}$, injectivity of $N$ is equivalent to the Jacobian determinant
  of $g_{\kappa^o}$ at $c$, viewed as a polynomial function of $\kappa$, having a monomial of total
  degree $s$ with a nonzero coefficient;
* $N$ is injective exactly when there exist positive rate constants $\kappa$ and a vector
  $c \in \mathbb{R}^S_{>0}$ for which the kernel of $J_c(f_\kappa)$ meets $\Gamma$ only in $0$;
* $N$ is injective exactly when there exist a set $I \subseteq S$ of $n - s$ species and $s$
  reactions $y^j \to y'^j$ ($j < s$) of the projected network $N_I$ such that both the vectors
  $y^j - y'^j$ and the complexes $y^j$ are linearly independent; here $N_I$ is the network on the
  species outside $I$ whose reactions are the pairs $\pi_I(y) \to \pi_I(y')$ for the reactions
  $y \to y'$ of $N$, with $\pi_I$ the projection that forgets the coordinates in $I$, each pair
  taken once and the pair $0 \to 0$ left out.

The proof does not use the closedness of $N$, which is the setting of the source.

Source: [E. Feliu and C. Wiuf, *Preclusion of switch behavior in reaction networks with mass-action
kinetics* (arXiv:1109.5149v3, Definition 3.1, p. 5; §5, Definition 5.1 and the paragraph after
Remark 5.5, pp. 9–11; Theorem 5.6, p. 12; Definition 4.1, p. 7, and Corollary 5.12, p. 13;
Definition 3.7, p. 6; §7, p. 17; §8, p. 20; Theorem 9.1, p. 22)][feliu2011preclusion], for networks
whose reactions form a finite set without reactions $y \to y$ (Definition 2.1, p. 3), where in
Theorem 9.1 $I$ ranges over the sets of $n - s$ species in $O(N)$; the statement for finite indexed
families of reactions and for every set $I$ of $n - s$ species is derived here. -/
theorem isInjective_criteria [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ) :
    (IsInjective N → ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∀ a b : S → ℝ, (∀ s, 0 < a s) →
      (∀ s, 0 < b s) → a - b ∈ N.stoichiometricSubspace → N.massActionField k a = 0 →
        N.massActionField k b = 0 → a = b) ∧
    (IsInjective N ↔ ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∀ c : S → ℝ, (∀ s, 0 < c s) →
      LinearMap.ker (fderiv ℝ (N.massActionField k) c).toLinearMap ⊓
        N.stoichiometricSubspace = ⊥) ∧
    (IsInjective N → ∀ k : ρ → ℝ, (∀ r, 0 < k r) → ∀ c : S → ℝ, (∀ s, 0 < c s) →
      ¬ IsDegenerateSteadyState N k c) ∧
    (N.stoichiometricSubspace ≠ ⊤ → IsInjective (fullyOpen N) →
      (∀ c : S → ℝ, (∀ s, 0 < c s) → (IsInjective N ↔ ∃ m : ρ →₀ ℕ,
        m.degree = Module.finrank ℝ N.stoichiometricSubspace ∧
          (openJacobianDet N c).coeff m ≠ 0)) ∧
      (IsInjective N ↔ ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∃ c : S → ℝ, (∀ s, 0 < c s) ∧
        LinearMap.ker (fderiv ℝ (N.massActionField k) c).toLinearMap ⊓
          N.stoichiometricSubspace = ⊥) ∧
      (IsInjective N ↔ ∃ I : Finset S,
        I.card = Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace ∧
        ∃ t : Fin (Module.finrank ℝ N.stoichiometricSubspace) → projectedReactions N I,
          LinearIndependent ℝ (fun j i => ((projectedNetwork N I).src (t j) i : ℝ) -
            (projectedNetwork N I).prod (t j) i) ∧
          LinearIndependent ℝ (fun j i => ((projectedNetwork N I).src (t j) i : ℝ)))) :=
  ⟨fun hN _ hk _ _ ha hb hab hfa hfb =>
      eq_of_isInjective_of_massActionField_eq_zero hN hk ha hb hab hfa hfb,
    isInjective_iff_ker_fderiv_inf_eq_bot N,
    fun hN _ hk _ hc => not_isDegenerateSteadyState_of_isInjective hN hk hc,
    fun _ hopen => ⟨fun _ hc => isInjective_iff_exists_coeff_openJacobianDet_ne_zero N hopen hc,
      isInjective_iff_exists_ker_fderiv_inf_eq_bot N hopen,
      isInjective_iff_exists_projectedNetwork N hopen⟩⟩

end Domains.Biology.Dynamics.MassActionInjectivity
