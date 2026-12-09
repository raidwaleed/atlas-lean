/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The injectivity criterion for reaction networks in a stirred-tank reactor

Proves both Craciun–Feinberg (2005) injectivity criteria for chemical reaction networks with
natural-number stoichiometry operated in a continuous-flow stirred-tank reactor (outflow reactions
`s → 0` for every species `s`):

* `isInjective_iff_jacobianDet_ne_zero` (Craciun–Feinberg 2005, Theorem 3.1): `N` is injective if
  and only if `det (∂p_N/∂c (c, k)) ≠ 0` for all positive concentrations `c` and positive rate
  constants `k`.
* `isInjective_iff_coeff_jacobianDet_nonneg` (Craciun–Feinberg 2005, Theorem 3.3): `N` is
  injective if and only if every coefficient of `det (∂p_N/∂c)` as a polynomial in `c` and `k` is
  nonnegative.

Sources: G. Craciun, M. Feinberg, "Multiple equilibria in complex chemical reaction networks:
I. The injectivity property", SIAM J. Appl. Math. 65 (2005) 1526–1546, Definitions 2.1–2.8,
Theorems 3.1 and 3.3.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.InjectivityCriterionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- For finite species `S` (`[Fintype S]`) and finite reactions `ρ` (`[Fintype ρ]`), the
species-formation function of the network in a stirred-tank reactor, with rate constants
`k (Sum.inl r)` for the true reactions `r` and `k (Sum.inr s)` for the outflow reactions
`s → 0`: `p_N(c, k)_s = ∑_{r : ρ} k_r c^{src r} (src r s - prod r s) + k_{s→0} c_s`, where
`c^{src r} = ∏_{s' : S} c_{s'} ^ (src r s')`. -/
noncomputable def formationRate [Fintype S] [Fintype ρ] (k : ρ ⊕ S → ℝ) (c : S → ℝ) :
    S → ℝ :=
  fun s => (∑ r, k (.inl r) * (∏ s', c s' ^ N.src r s') * ((N.src r s : ℝ) - N.prod r s)) +
    k (.inr s) * c s

/-- The network is injective: for every choice of positive rate constants on the true and outflow
reactions, the species-formation function is injective on positive concentrations. -/
def IsInjective [Fintype S] [Fintype ρ] : Prop :=
  ∀ k : ρ ⊕ S → ℝ, (∀ i, 0 < k i) → Set.InjOn (formationRate N k) {c | ∀ s, 0 < c s}

/-- For finite species (`[Fintype S]`) and finite reactions (`[Fintype ρ]`), the
species-formation function as an integer polynomial in the concentrations `X (inl s)` and the
rate constants `X (inr i)`. -/
noncomputable def formationPoly [Fintype S] [Fintype ρ] (s : S) :
    MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
  (∑ r, X (.inr (.inl r)) * (∏ s', X (.inl s') ^ N.src r s') *
      C ((N.src r s : ℤ) - N.prod r s)) +
    X (.inr (.inr s)) * X (.inl s)

/-- For finite species (`[Fintype S]`) and finite reactions (`[Fintype ρ]`), the determinant of
the Jacobian matrix `∂p_N/∂c`, as an integer polynomial in the concentrations and the rate
constants. -/
noncomputable def jacobianDetPoly [Fintype S] [DecidableEq S] [Fintype ρ] :
    MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
  (Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)).det

/-! ## Section 1: Explicit Jacobian entries and column-scaled matrix -/

section Jacobian

private lemma pderiv_prod_eq_zero {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) (v : S ⊕ (ρ ⊕ S))
    (hf : ∀ t ∈ s, pderiv v (f t) = 0) :
    pderiv v (∏ t ∈ s, f t) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz,
      hf a (Finset.mem_insert_self a s),
      ih (fun t ht => hf t (Finset.mem_insert_of_mem ht))]
    simp

private lemma pderiv_prod_pow [Fintype S] (y : S → ℕ) (s' : S) :
    X (.inl s') *
        pderiv (R := ℤ) (σ := S ⊕ (ρ ⊕ S)) (.inl s') (∏ t : S, X (.inl t) ^ y t) =
      C (y s' : ℤ) * (∏ t : S, X (.inl t) ^ y t) := by
  classical
  have hsplit : (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ y t) =
      X (.inl s') ^ y s' * ∏ t ∈ Finset.univ.erase s', X (.inl t) ^ y t :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s')).symm
  rw [hsplit, Derivation.leibniz]
  have hzero : pderiv (R := ℤ) (σ := S ⊕ (ρ ⊕ S)) (.inl s')
      (∏ t ∈ Finset.univ.erase s', X (.inl t) ^ y t) = 0 := by
    refine pderiv_prod_eq_zero _ _ _ fun t ht => ?_
    have hne : t ≠ s' := Finset.ne_of_mem_erase ht
    rw [Derivation.leibniz_pow, pderiv_X]
    simp [hne]
  simp only [hzero, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul,
    nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos (y s') with h0 | hpos
  · simp [h0]
  · have hpow : (X (.inl s') : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) * X (.inl s') ^ (y s' - 1) =
        X (.inl s') ^ y s' := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [show C (y s' : ℤ) = (y s' : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) by simp, ← hpow]
    ring

/-- Column-scaled Jacobian entry: multiplying column `s'` of `∂p_N/∂c` by `X (.inl s')` eliminates
all divisions and expresses each entry as a rank-one sum over `ρ ⊕ S`. -/
private lemma mul_pderiv_formationPoly [Fintype S] [DecidableEq S] [Fintype ρ] (s s' : S) :
    X (.inl s') * pderiv (.inl s') (formationPoly N s) =
      (∑ r : ρ, X (.inr (.inl r)) * (∏ t : S, X (.inl t) ^ N.src r t) *
          C ((N.src r s' : ℤ) * ((N.src r s : ℤ) - N.prod r s))) +
        if s = s' then X (.inr (.inr s)) * X (.inl s) else 0 := by
  classical
  simp only [formationPoly, map_add, map_sum, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hp1 : pderiv (R := ℤ) (σ := S ⊕ (ρ ⊕ S)) (.inl s') (X (.inr (.inl r))) = 0 := by
      simp [pderiv_X]
    have hpd : pderiv (R := ℤ) (σ := S ⊕ (ρ ⊕ S)) (.inl s')
        (X (.inr (.inl r)) * (∏ t : S, X (.inl t) ^ N.src r t) *
          C ((N.src r s : ℤ) - N.prod r s)) =
        C ((N.src r s : ℤ) - N.prod r s) * X (.inr (.inl r)) *
          pderiv (.inl s') (∏ t : S, X (.inl t) ^ N.src r t) := by
      rw [Derivation.leibniz, pderiv_C, smul_zero, zero_add, Derivation.leibniz, hp1,
        smul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [hpd]
    have hp := pderiv_prod_pow (ρ := ρ) (N.src r) s'
    have h1 : (X (Sum.inl s') : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) *
          (C ((N.src r s : ℤ) - N.prod r s) * X (Sum.inr (Sum.inl r)) *
            pderiv (Sum.inl s') (∏ t : S, X (Sum.inl t) ^ N.src r t)) =
        X (Sum.inr (Sum.inl r)) * C ((N.src r s : ℤ) - N.prod r s) *
          (X (Sum.inl s') * pderiv (Sum.inl s') (∏ t : S, X (Sum.inl t) ^ N.src r t)) := by ring
    rw [h1, hp, map_mul]
    ring
  · have hp1 : pderiv (R := ℤ) (σ := S ⊕ (ρ ⊕ S)) (.inl s') (X (.inr (.inr s))) = 0 := by
      simp [pderiv_X]
    rw [Derivation.leibniz, hp1, smul_zero, add_zero, pderiv_X, smul_eq_mul]
    by_cases h : s = s'
    · subst h; simp; ring
    · simp [h]

/-- Scaled Jacobian matrix `J̃(s, s') = X (.inl s') * ∂(formationPoly N s)/∂(X (.inl s'))`. -/
private noncomputable def scaledJacMatrix [Fintype S] [DecidableEq S] [Fintype ρ] :
    Matrix S S (MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) :=
  Matrix.of fun s s' => X (.inl s') * pderiv (.inl s') (formationPoly N s)

private lemma det_scaledJacMatrix [Fintype S] [DecidableEq S] [Fintype ρ] :
    (scaledJacMatrix N).det = (∏ s : S, X (.inl s)) * jacobianDetPoly N := by
  have hmul : scaledJacMatrix N =
      (Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)) *
        Matrix.diagonal (fun s' => X (.inl s')) := by
    ext s s'
    simp [scaledJacMatrix, Matrix.mul_diagonal, mul_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal, jacobianDetPoly, mul_comm]

/-- Evaluating `scaledJacMatrix N` at `(c, k)` acts on `h : S → ℝ` by
`∑ r, k (inl r) c^{src r} ⟨src r, h⟩ (src r s - prod r s) + k (inr s) c_s h_s`. -/
private lemma aeval_scaledJacMatrix_mulVec [Fintype S] [DecidableEq S] [Fintype ρ]
    (c : S → ℝ) (k : ρ ⊕ S → ℝ) (h : S → ℝ) (s : S) :
    ((scaledJacMatrix N).map (aeval (Sum.elim c k))).mulVec h s =
      (∑ r : ρ, k (.inl r) * (∏ t : S, c t ^ N.src r t) *
          (∑ s' : S, (N.src r s' : ℝ) * h s') * ((N.src r s : ℝ) - N.prod r s)) +
        k (.inr s) * c s * h s := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, scaledJacMatrix, Matrix.of_apply,
    mul_pderiv_formationPoly, map_add, map_sum, map_mul, map_prod, map_pow, aeval_X, aeval_C,
    Sum.elim_inl, Sum.elim_inr, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [map_sub, map_natCast]
    ring
  · rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hne
      have h' : s ≠ s' := hne.symm
      simp [h']
    · intro hmem; exact absurd (Finset.mem_univ s) hmem

private lemma aeval_det_scaledJacMatrix [Fintype S] [DecidableEq S] [Fintype ρ]
    (c : S → ℝ) (k : ρ ⊕ S → ℝ) :
    ((scaledJacMatrix N).map (aeval (Sum.elim c k))).det =
      (∏ s : S, c s) * aeval (Sum.elim c k) (jacobianDetPoly N) := by
  have hmap := RingHom.map_det (aeval (Sum.elim c k)).toRingHom (scaledJacMatrix N)
  change aeval (Sum.elim c k) (scaledJacMatrix N).det =
    ((scaledJacMatrix N).map (aeval (Sum.elim c k))).det at hmap
  rw [← hmap, det_scaledJacMatrix, map_mul, map_prod]
  simp

end Jacobian

/-! ## Section 2: Craciun–Feinberg Theorem 3.1 (`isInjective_iff_jacobianDet_ne_zero`) -/

section Theorem31

/-- Positive difference-quotient factor `ψ(x) = (e^x - 1) / x` (with `ψ(0) = 1`). -/
private noncomputable def expQuot (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

private lemma expQuot_pos (x : ℝ) : 0 < expQuot x := by
  unfold expQuot
  split_ifs with h
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos_of_neg_of_neg (by linarith [Real.exp_lt_one_iff.mpr hlt]) hlt
    · exact div_pos (by linarith [Real.one_lt_exp_iff.mpr hgt]) hgt

private lemma expQuot_mul (x : ℝ) : expQuot x * x = Real.exp x - 1 := by
  unfold expQuot
  split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ h

private lemma prod_pow_eq_exp_sum [Fintype S] (y : S → ℕ) (h : S → ℝ) :
    (∏ s' : S, Real.exp (h s') ^ y s') = Real.exp (∑ s' : S, (y s' : ℝ) * h s') := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun s' _ => ?_
  rw [← Real.exp_nat_mul]

private lemma prod_pow_sub_prod_pow [Fintype S] (y : S → ℕ) {a b : S → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) :
    (∏ s' : S, a s' ^ y s') - (∏ s' : S, b s' ^ y s') =
      (∏ s' : S, b s' ^ y s') *
        expQuot (∑ s' : S, (y s' : ℝ) * Real.log (a s' / b s')) *
        (∑ s' : S, (y s' : ℝ) * Real.log (a s' / b s')) := by
  rw [mul_assoc, expQuot_mul, ← prod_pow_eq_exp_sum]
  have ha_eq : ∀ s' : S, a s' = b s' * Real.exp (Real.log (a s' / b s')) := fun s' => by
    rw [Real.exp_log (div_pos (ha s') (hb s')), mul_div_cancel₀ _ (hb s').ne']
  have hprod : (∏ s' : S, a s' ^ y s') =
      (∏ s' : S, b s' ^ y s') * (∏ s' : S, Real.exp (Real.log (a s' / b s')) ^ y s') := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s' _ => ?_
    rw [← mul_pow, ← ha_eq s']
  rw [hprod]
  ring

/-- **Injectivity criterion for natural-number coefficients** (the case of natural-number
coefficients of Craciun–Feinberg 2005, Theorem 3.1). Let `N` be a network whose complexes have
natural-number coefficients, with finitely many species and reactions, with no reaction from a
complex to itself and at most one reaction between two complexes, operated with an outflow
reaction for every species. Then `N` is injective if and only if the Jacobian determinant
`det (∂p_N/∂c (c, k))` is nonzero for all positive concentrations `c` and all positive rate
constants `k`.

Source: G. Craciun, M. Feinberg, SIAM J. Appl. Math. 65 (2005) 1526–1546, Theorem 3.1. -/
theorem isInjective_iff_jacobianDet_ne_zero [Fintype S] [DecidableEq S] [Fintype ρ]
    (hloop : ∀ r, N.src r ≠ N.prod r)
    (hsimple : Function.Injective fun r => (N.src r, N.prod r)) :
    IsInjective N ↔ ∀ (c : S → ℝ) (k : ρ ⊕ S → ℝ), (∀ s, 0 < c s) → (∀ i, 0 < k i) →
      aeval (Sum.elim c k) (jacobianDetPoly N) ≠ 0 := by
  have _ := hloop
  have _ := hsimple
  constructor
  · -- (⇒) If `det J(c, k) = 0`, pick nonzero `h` with `J̃(c, k) h = 0` and build `a ≠ b` with
    -- `p_N(a, k̃) = p_N(b, k̃)` using `a_s = exp(h_s)`, `b_s = 1`.
    intro hinj c k hc hk hdet0
    let M : Matrix S S ℝ := (scaledJacMatrix N).map (aeval (Sum.elim c k))
    have hM_det : M.det = 0 := by
      dsimp only [M]
      rw [aeval_det_scaledJacMatrix, hdet0, mul_zero]
    obtain ⟨h, hh_ne, hh_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM_det
    let a : S → ℝ := fun s => Real.exp (h s)
    let b : S → ℝ := fun _ => 1
    let k' : ρ ⊕ S → ℝ := Sum.elim
      (fun r => k (.inl r) * (∏ t : S, c t ^ N.src r t) /
        expQuot (∑ s' : S, (N.src r s' : ℝ) * h s'))
      (fun s => k (.inr s) * c s / expQuot (h s))
    have hk' : ∀ i, 0 < k' i := by
      rintro (r | s)
      · exact div_pos (mul_pos (hk (.inl r)) (Finset.prod_pos fun t _ => pow_pos (hc t) _))
          (expQuot_pos _)
      · exact div_pos (mul_pos (hk (.inr s)) (hc s)) (expQuot_pos _)
    have ha_pos : ∀ s, 0 < a s := fun s => Real.exp_pos (h s)
    have hb_pos : ∀ s, 0 < b s := fun _ => zero_lt_one
    have hrate_eq : formationRate N k' a = formationRate N k' b := by
      funext s
      have hrow : M.mulVec h s = 0 := congr_fun hh_ker s
      rw [aeval_scaledJacMatrix_mulVec] at hrow
      suffices hsub : formationRate N k' a s - formationRate N k' b s = 0 from
        sub_eq_zero.mp hsub
      simp only [formationRate, a, b, k', Sum.elim_inl, Sum.elim_inr, one_pow,
        Finset.prod_const_one, mul_one]
      have hterm : ∀ r : ρ,
          k (.inl r) * (∏ t : S, c t ^ N.src r t) /
              expQuot (∑ s' : S, (N.src r s' : ℝ) * h s') *
              (∏ s' : S, Real.exp (h s') ^ N.src r s') * ((N.src r s : ℝ) - N.prod r s) -
            k (.inl r) * (∏ t : S, c t ^ N.src r t) /
              expQuot (∑ s' : S, (N.src r s' : ℝ) * h s') * ((N.src r s : ℝ) - N.prod r s) =
          k (.inl r) * (∏ t : S, c t ^ N.src r t) *
            (∑ s' : S, (N.src r s' : ℝ) * h s') * ((N.src r s : ℝ) - N.prod r s) := by
        intro r
        rw [prod_pow_eq_exp_sum]
        set u : ℝ := ∑ s' : S, (N.src r s' : ℝ) * h s'
        have hq : expQuot u ≠ 0 := (expQuot_pos u).ne'
        have hexp : Real.exp u - 1 = expQuot u * u := (expQuot_mul u).symm
        calc k (.inl r) * (∏ t : S, c t ^ N.src r t) / expQuot u * Real.exp u *
                ((N.src r s : ℝ) - N.prod r s) -
              k (.inl r) * (∏ t : S, c t ^ N.src r t) / expQuot u *
                ((N.src r s : ℝ) - N.prod r s)
            = k (.inl r) * (∏ t : S, c t ^ N.src r t) / expQuot u * (Real.exp u - 1) *
                ((N.src r s : ℝ) - N.prod r s) := by ring
          _ = k (.inl r) * (∏ t : S, c t ^ N.src r t) * u *
                ((N.src r s : ℝ) - N.prod r s) := by
                rw [hexp]; field_simp [hq]
      have hout : k (.inr s) * c s / expQuot (h s) * Real.exp (h s) -
          k (.inr s) * c s / expQuot (h s) = k (.inr s) * c s * h s := by
        have hq : expQuot (h s) ≠ 0 := (expQuot_pos (h s)).ne'
        have hexp : Real.exp (h s) - 1 = expQuot (h s) * h s := (expQuot_mul (h s)).symm
        calc k (.inr s) * c s / expQuot (h s) * Real.exp (h s) -
              k (.inr s) * c s / expQuot (h s)
            = k (.inr s) * c s / expQuot (h s) * (Real.exp (h s) - 1) := by ring
          _ = k (.inr s) * c s * h s := by rw [hexp]; field_simp [hq]
      have hcomb : ((∑ r : ρ, k (.inl r) * (∏ t : S, c t ^ N.src r t) /
              expQuot (∑ s' : S, (N.src r s' : ℝ) * h s') *
              (∏ s' : S, Real.exp (h s') ^ N.src r s') * ((N.src r s : ℝ) - N.prod r s)) +
            k (.inr s) * c s / expQuot (h s) * Real.exp (h s)) -
          ((∑ r : ρ, k (.inl r) * (∏ t : S, c t ^ N.src r t) /
              expQuot (∑ s' : S, (N.src r s' : ℝ) * h s') * ((N.src r s : ℝ) - N.prod r s)) +
            k (.inr s) * c s / expQuot (h s)) =
          (∑ r : ρ, k (.inl r) * (∏ t : S, c t ^ N.src r t) *
              (∑ s' : S, (N.src r s' : ℝ) * h s') * ((N.src r s : ℝ) - N.prod r s)) +
            k (.inr s) * c s * h s := by
        rw [show ∀ A B C D : ℝ, (A + B) - (C + D) = (A - C) + (B - D) by intros; ring,
          ← Finset.sum_sub_distrib, hout]
        congr 1
        exact Finset.sum_congr rfl fun r _ => hterm r
      rw [hcomb, hrow]
    have hab : a = b := hinj k' hk' ha_pos hb_pos hrate_eq
    apply hh_ne
    funext s
    have hs : Real.exp (h s) = Real.exp 0 := by simpa [a, b] using congr_fun hab s
    exact Real.exp_injective hs
  · -- (⇐) If `p_N(a, k) = p_N(b, k)` with `a ≠ b`, set `h_s = log(a_s / b_s) ≠ 0` and build
    -- `k̃ > 0` with `J̃(1, k̃) h = 0`, contradicting `det J(1, k̃) ≠ 0`.
    intro hdet k hk a ha b hb hab
    by_contra hne
    let h : S → ℝ := fun s => Real.log (a s / b s)
    have hh_ne : h ≠ 0 := by
      intro h0
      apply hne
      funext s
      have hs : Real.log (a s / b s) = 0 := congr_fun h0 s
      have h1 : a s / b s = 1 := by
        rw [← Real.exp_log (div_pos (ha s) (hb s)), hs, Real.exp_zero]
      exact (div_eq_one_iff_eq (hb s).ne').mp h1
    let c1 : S → ℝ := fun _ => 1
    let k' : ρ ⊕ S → ℝ := Sum.elim
      (fun r => k (.inl r) * (∏ s' : S, b s' ^ N.src r s') *
        expQuot (∑ s' : S, (N.src r s' : ℝ) * h s'))
      (fun s => k (.inr s) * b s * expQuot (h s))
    have hc1 : ∀ s, 0 < c1 s := fun _ => zero_lt_one
    have hk' : ∀ i, 0 < k' i := by
      rintro (r | s)
      · exact mul_pos (mul_pos (hk (.inl r)) (Finset.prod_pos fun s' _ => pow_pos (hb s') _))
          (expQuot_pos _)
      · exact mul_pos (mul_pos (hk (.inr s)) (hb s)) (expQuot_pos _)
    let M : Matrix S S ℝ := (scaledJacMatrix N).map (aeval (Sum.elim c1 k'))
    have hker : M.mulVec h = 0 := by
      funext s
      dsimp only [M]
      rw [aeval_scaledJacMatrix_mulVec]
      simp only [c1, k', Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one]
      have hdiff : formationRate N k a s - formationRate N k b s = 0 := by rw [hab, sub_self]
      simp only [formationRate] at hdiff
      have hterm : ∀ r : ρ,
          k (.inl r) * (∏ s' : S, b s' ^ N.src r s') *
              expQuot (∑ s' : S, (N.src r s' : ℝ) * h s') *
              (∑ s' : S, (N.src r s' : ℝ) * h s') * ((N.src r s : ℝ) - N.prod r s) =
          k (.inl r) * (∏ s' : S, a s' ^ N.src r s') * ((N.src r s : ℝ) - N.prod r s) -
            k (.inl r) * (∏ s' : S, b s' ^ N.src r s') * ((N.src r s : ℝ) - N.prod r s) := by
        intro r
        have hp := prod_pow_sub_prod_pow (N.src r) ha hb
        calc k (.inl r) * (∏ s' : S, b s' ^ N.src r s') *
                expQuot (∑ s' : S, (N.src r s' : ℝ) * h s') *
                (∑ s' : S, (N.src r s' : ℝ) * h s') * ((N.src r s : ℝ) - N.prod r s)
            = k (.inl r) * ((∏ s' : S, b s' ^ N.src r s') *
                expQuot (∑ s' : S, (N.src r s' : ℝ) * h s') *
                (∑ s' : S, (N.src r s' : ℝ) * h s')) * ((N.src r s : ℝ) - N.prod r s) := by ring
          _ = k (.inl r) * ((∏ s' : S, a s' ^ N.src r s') - (∏ s' : S, b s' ^ N.src r s')) *
                ((N.src r s : ℝ) - N.prod r s) := by rw [← hp]
          _ = _ := by ring
      have hout : k (.inr s) * b s * expQuot (h s) * h s =
          k (.inr s) * a s - k (.inr s) * b s := by
        have h1 : b s * (expQuot (h s) * h s) = a s - b s := by
          rw [expQuot_mul, Real.exp_log (div_pos (ha s) (hb s))]
          field_simp [(hb s).ne']
        calc k (.inr s) * b s * expQuot (h s) * h s
            = k (.inr s) * (b s * (expQuot (h s) * h s)) := by ring
          _ = k (.inr s) * (a s - b s) := by rw [h1]
          _ = _ := by ring
      calc (∑ r : ρ, k (.inl r) * (∏ s' : S, b s' ^ N.src r s') *
              expQuot (∑ s' : S, (N.src r s' : ℝ) * h s') *
              (∑ s' : S, (N.src r s' : ℝ) * h s') * ((N.src r s : ℝ) - N.prod r s)) +
            k (.inr s) * b s * expQuot (h s) * h s
          = (∑ r : ρ, (k (.inl r) * (∏ s' : S, a s' ^ N.src r s') *
                ((N.src r s : ℝ) - N.prod r s) -
              k (.inl r) * (∏ s' : S, b s' ^ N.src r s') * ((N.src r s : ℝ) - N.prod r s))) +
            (k (.inr s) * a s - k (.inr s) * b s) := by
              rw [hout]; congr 1; exact Finset.sum_congr rfl fun r _ => hterm r
        _ = ((∑ r : ρ, k (.inl r) * (∏ s' : S, a s' ^ N.src r s') *
                ((N.src r s : ℝ) - N.prod r s)) + k (.inr s) * a s) -
            ((∑ r : ρ, k (.inl r) * (∏ s' : S, b s' ^ N.src r s') *
                ((N.src r s : ℝ) - N.prod r s)) + k (.inr s) * b s) := by
              rw [Finset.sum_sub_distrib]; ring
        _ = 0 := hdiff
    have hM_det : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨h, hh_ne, hker⟩
    have hdet_eq : M.det = aeval (Sum.elim c1 k') (jacobianDetPoly N) := by
      dsimp only [M]
      rw [aeval_det_scaledJacMatrix]
      simp [c1]
    exact hdet c1 k' hc1 hk' (hdet_eq ▸ hM_det)

end Theorem31

/-! ## Section 3: Multi-affine expansion and Craciun–Feinberg Theorem 3.3 -/

section Theorem33

/-- Monomial associated with reaction/outflow index `i : ρ ⊕ S` in the column-scaled Jacobian:
`X (inr (inl r)) * X^{src r}` for true reaction `r`, and `X (inr (inr t)) * X (inl t)` for
outflow `t`. -/
private noncomputable def idxExp [Fintype S] (i : ρ ⊕ S) : S ⊕ (ρ ⊕ S) →₀ ℕ :=
  match i with
  | .inl r => Finsupp.single (.inr (.inl r)) 1 + ∑ t : S, Finsupp.single (.inl t) (N.src r t)
  | .inr t => Finsupp.single (.inr (.inr t)) 1 + Finsupp.single (.inl t) 1

private lemma monomial_idxExp [Fintype S] (i : ρ ⊕ S) :
    monomial (idxExp N i) (1 : ℤ) =
      match i with
      | .inl r => X (.inr (.inl r)) * ∏ t : S, X (.inl t) ^ N.src r t
      | .inr t => X (.inr (.inr t)) * X (.inl t) := by
  cases i with
  | inl r =>
    have hprod : (∏ t : S,
          (X (Sum.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t) =
        monomial (∑ t : S, Finsupp.single (Sum.inl t) (N.src r t)) (1 : ℤ) := by
      have h1 : ∀ t : S, (X (Sum.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t =
          monomial (Finsupp.single (Sum.inl t) (N.src r t)) (1 : ℤ) := fun t => by
        rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp_rw [h1]
      rw [← monomial_sum_one]
    dsimp only [idxExp]
    rw [hprod, X, monomial_mul_monomial, one_mul]
  | inr t =>
    simp only [idxExp, X, monomial_mul_monomial, one_mul]

/-- Left factor `u(i, s)` and right factor `v(i, s')` of the rank-one integer matrix attached to
index `i : ρ ⊕ S`. -/
private def leftVec [DecidableEq S] (i : ρ ⊕ S) (s : S) : ℤ :=
  match i with
  | .inl r => (N.src r s : ℤ) - N.prod r s
  | .inr t => if s = t then 1 else 0

private def rightVec [DecidableEq S] (i : ρ ⊕ S) (s' : S) : ℤ :=
  match i with
  | .inl r => (N.src r s' : ℤ)
  | .inr t => if s' = t then 1 else 0

private lemma scaledJacMatrix_eq_sum [Fintype S] [DecidableEq S] [Fintype ρ] (s s' : S) :
    scaledJacMatrix N s s' =
      ∑ i : ρ ⊕ S, monomial (idxExp N i) (1 : ℤ) * C (leftVec N i s * rightVec N i s') := by
  rw [scaledJacMatrix, Matrix.of_apply, mul_pderiv_formationPoly, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [monomial_idxExp]
    simp only [leftVec, rightVec, mul_comm]
  · rw [Finset.sum_eq_single s']
    · rw [monomial_idxExp]
      simp only [leftVec, rightVec, ↓reduceIte, mul_one]
      by_cases h : s = s'
      · subst h; simp
      · simp [h]
    · intro t _ hne
      simp [rightVec, hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ s') hmem

/-- Multi-affine expansion of `(∏ s, X (.inl s)) * jacobianDetPoly N`: each term is supported on a
distinct monomial `∑ i ∈ I, idxExp N i` indexed by a subset `I ⊆ ρ ⊕ S` of size `|S|`. -/
private lemma det_scaledJacMatrix_expansion [Fintype S] [DecidableEq S] [Fintype ρ] :
    ∃ d : Finset (ρ ⊕ S) → ℤ,
      (∏ s : S, X (.inl s)) * jacobianDetPoly N =
        ∑ I ∈ Finset.powersetCard (Fintype.card S) (Finset.univ : Finset (ρ ⊕ S)),
          monomial (∑ i ∈ I, idxExp N i) (d I) := by
  classical
  rw [← det_scaledJacMatrix, Matrix.det_apply]
  -- Expand each entry as a sum over `i : ρ ⊕ S` and swap `∏ s'` with `∑ i`
  have hexp : ∀ σ : Equiv.Perm S,
      (∏ s' : S, scaledJacMatrix N (σ s') s') =
        ∑ f : S → ρ ⊕ S,
          (∏ s' : S, monomial (idxExp N (f s')) (1 : ℤ)) *
            C (∏ s' : S, leftVec N (f s') (σ s') * rightVec N (f s') s') := by
    intro σ
    simp_rw [scaledJacMatrix_eq_sum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  -- Factor out `∏ s', monomial (idxExp N (f s')) 1` and recognize `det (leftVec N (f s') s)`
  have hterm : ∀ f : S → ρ ⊕ S,
      (∑ σ : Equiv.Perm S,
          Equiv.Perm.sign σ • ((∏ s' : S, monomial (idxExp N (f s')) (1 : ℤ)) *
            C (∏ s' : S, leftVec N (f s') (σ s') * rightVec N (f s') s'))) =
        monomial (∑ s' : S, idxExp N (f s'))
          ((∏ s' : S, rightVec N (f s') s') *
            (Matrix.of fun s s' => leftVec N (f s') s).det) := by
    intro f
    have hmon : (∏ s' : S, monomial (idxExp N (f s')) (1 : ℤ)) =
        monomial (∑ s' : S, idxExp N (f s')) (1 : ℤ) :=
      (monomial_sum_one Finset.univ (fun s' => idxExp N (f s'))).symm
    have hpull : ∀ σ : Equiv.Perm S,
        Equiv.Perm.sign σ • ((∏ s' : S, monomial (idxExp N (f s')) (1 : ℤ)) *
            C (∏ s' : S, leftVec N (f s') (σ s') * rightVec N (f s') s')) =
          (∏ s' : S, monomial (idxExp N (f s')) (1 : ℤ)) *
            C ((∏ s' : S, rightVec N (f s') s') *
              (Equiv.Perm.sign σ • ∏ s' : S, leftVec N (f s') (σ s'))) := by
      intro σ
      rw [Finset.prod_mul_distrib, map_mul, Units.smul_def, zsmul_eq_mul, Units.smul_def,
        zsmul_eq_mul, map_mul, map_mul, map_intCast]
      ring
    simp_rw [hpull, ← Finset.mul_sum, ← map_sum, ← Finset.mul_sum]
    rw [hmon, mul_comm, MvPolynomial.C_mul', smul_monomial, smul_eq_mul, mul_one]
    congr 1
    rw [Matrix.det_apply]
    rfl
  simp_rw [hterm]
  -- Non-injective `f` have two equal columns in `leftVec N (f s') s`, hence zero determinant
  have hnoninj : ∀ f : S → ρ ⊕ S, ¬ Function.Injective f →
      (Matrix.of fun s s' => leftVec N (f s') s).det = 0 := by
    intro f hni
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨s₁, s₂, heq, hne⟩ := hni
    exact Matrix.det_zero_of_column_eq hne (fun s => by simp [heq])
  -- Group the sum over injective `f` by `I = Finset.image f univ`
  let coeff_f : (S → ρ ⊕ S) → ℤ := fun f =>
    (∏ s' : S, rightVec N (f s') s') * (Matrix.of fun s s' => leftVec N (f s') s).det
  refine ⟨fun I => ∑ f : S → ρ ⊕ S with Function.Injective f ∧ Finset.image f Finset.univ = I,
      coeff_f f, ?_⟩
  have hsum_inj : (∑ f : S → ρ ⊕ S, monomial (∑ s' : S, idxExp N (f s')) (coeff_f f)) =
      ∑ f ∈ Finset.univ.filter (fun f : S → ρ ⊕ S => Function.Injective f),
        monomial (∑ s' : S, idxExp N (f s')) (coeff_f f) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : Function.Injective f
    · simp [hf]
    · simp [hf, coeff_f, hnoninj f hf]
  rw [hsum_inj]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun f : S → ρ ⊕ S => Function.Injective f))
    (t := Finset.powersetCard (Fintype.card S) (Finset.univ : Finset (ρ ⊕ S)))
    (g := fun f => Finset.image f Finset.univ)
    (f := fun f => monomial (∑ s' : S, idxExp N (f s')) (coeff_f f))
    (fun f hf => by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ])
  rw [← hfiber]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hinner :
      (∑ f ∈ (Finset.univ.filter (fun f : S → ρ ⊕ S => Function.Injective f)).filter
          (fun f => Finset.image f Finset.univ = I),
        monomial (∑ s' : S, idxExp N (f s')) (coeff_f f)) =
      ∑ f ∈ Finset.univ.filter (fun f : S → ρ ⊕ S =>
          Function.Injective f ∧ Finset.image f Finset.univ = I),
        monomial (∑ i ∈ I, idxExp N i) (coeff_f f) := by
    rw [Finset.filter_filter]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨hfinj, hfimg⟩ := (Finset.mem_filter.mp hf).2
    rw [← hfimg, Finset.sum_image (fun a _ b _ h => hfinj h)]
  rw [hinner, ← map_sum]

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Finsupp.add_apply, ih]

/-- The `Sum.inr`-component of `∑ i ∈ I, idxExp N i` is the indicator function of `I`. -/
private lemma sum_idxExp_inr [Fintype S] [DecidableEq ρ] [DecidableEq S]
    (I : Finset (ρ ⊕ S)) (i : ρ ⊕ S) :
    (∑ j ∈ I, idxExp N j) (.inr i) = if i ∈ I then 1 else 0 := by
  rw [finsupp_finset_sum_apply]
  have h1 : ∀ j : ρ ⊕ S, idxExp N j (.inr i) = if i = j then 1 else 0 := by
    intro j
    cases j with
    | inl r =>
      simp only [idxExp, Finsupp.add_apply, finsupp_finset_sum_apply, Finsupp.single_apply,
        Sum.inr.injEq]
      have h0 : (∑ t : S, (if Sum.inl t = Sum.inr i then N.src r t else 0)) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp
      rw [h0, add_zero]
      by_cases h : i = .inl r
      · subst h; simp
      · simp [h, Ne.symm h]
    | inr t =>
      simp only [idxExp, Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq]
      have h0 : (if (Sum.inl t : S ⊕ (ρ ⊕ S)) = Sum.inr i then 1 else 0) = 0 := by simp
      rw [h0, add_zero]
      by_cases h : i = .inr t
      · subst h; simp
      · simp [h, Ne.symm h]
  simp_rw [h1]
  by_cases hi : i ∈ I
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact absurd hi hnot
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj => by
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right hne]

/-- Evaluating `jacobianDetPoly N` at `k_inl = 0` gives `∏ s, k (inr s)`. -/
private lemma aeval_jacobianDetPoly_zero_true [Fintype S] [DecidableEq S] [Fintype ρ]
    (c : S → ℝ) (k_out : S → ℝ) :
    aeval (Sum.elim c (Sum.elim (fun _ : ρ => (0 : ℝ)) k_out)) (jacobianDetPoly N) =
      ∏ s : S, k_out s := by
  classical
  let f := aeval (R := ℤ) (S₁ := ℝ) (Sum.elim c (Sum.elim (fun _ : ρ => (0 : ℝ)) k_out))
  have hmap := RingHom.map_det f.toRingHom
    (Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s))
  change f (jacobianDetPoly N) =
    ((Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)).map f).det at hmap
  have hmat : ((Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)).map f) =
      Matrix.diagonal k_out := by
    ext s s'
    simp only [Matrix.map_apply, Matrix.of_apply, formationPoly, map_add, map_sum,
      Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
      map_mul, f, aeval_X, Sum.elim_inr, Matrix.diagonal]
    by_cases h : s = s'
    · subst h; simp
    · simp [h]
  change f (jacobianDetPoly N) = ∏ s : S, k_out s
  rw [hmap, hmat, Matrix.det_diagonal]

/-- The outflow monomial `∏ s, X (inr (inr s))` has coefficient `1` in `jacobianDetPoly N`. -/
private lemma coeff_outflow_jacobianDetPoly [Fintype S] [DecidableEq S] [Fintype ρ] :
    (jacobianDetPoly N).coeff (∑ s : S, Finsupp.single (.inr (.inr s)) 1) = 1 := by
  classical
  let φ : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ →ₐ[ℤ] MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
    aeval (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun s => X (.inr (.inr s)))))
  have hφ_det : φ (jacobianDetPoly N) =
      monomial (∑ s : S, Finsupp.single (.inr (.inr s)) 1) (1 : ℤ) := by
    have hmap := RingHom.map_det φ.toRingHom
      (Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s))
    change φ (jacobianDetPoly N) =
      ((Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)).map φ).det at hmap
    have hmat : ((Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)).map φ) =
        Matrix.diagonal (fun s => X (.inr (.inr s))) := by
      ext s s'
      simp only [Matrix.map_apply, Matrix.of_apply, formationPoly, map_add, map_sum,
        Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
        map_mul, φ, aeval_X, Sum.elim_inr, Sum.elim_inl, zero_mul, mul_zero, Matrix.diagonal]
      by_cases h : s = s'
      · subst h; simp
      · simp [h]
    rw [hmap, hmat, Matrix.det_diagonal]
    change (∏ s : S, monomial (Finsupp.single (Sum.inr (Sum.inr s)) 1) (1 : ℤ)) = _
    exact (monomial_sum_one Finset.univ (fun s => Finsupp.single (Sum.inr (Sum.inr s)) 1)).symm
  -- Extract coefficient of `m₀ = ∑ s, single (inr (inr s)) 1` on both sides
  set m₀ : S ⊕ (ρ ⊕ S) →₀ ℕ := ∑ s : S, Finsupp.single (.inr (.inr s)) 1
  have hφ_mon : ∀ m : S ⊕ (ρ ⊕ S) →₀ ℕ,
      (φ (monomial m (1 : ℤ))).coeff m₀ = if m = m₀ then 1 else 0 := by
    intro m
    rw [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
    simp_rw [map_pow]
    by_cases hsupp : ∀ v ∈ m.support, ∃ s : S, v = .inr (.inr s)
    · have hprod : (∏ v ∈ m.support, φ (X v) ^ m v) = monomial m (1 : ℤ) := by
        have h1 : ∀ v ∈ m.support,
            φ (X v) ^ m v = monomial (Finsupp.single v (m v)) (1 : ℤ) := by
          intro v hv
          obtain ⟨s, rfl⟩ := hsupp v hv
          dsimp only [φ]
          rw [aeval_X, Sum.elim_inr, Sum.elim_inr, X, monomial_pow, one_pow,
            Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [Finset.prod_congr rfl h1, ← monomial_sum_one]
        exact congr_arg (fun e => monomial e (1 : ℤ)) (Finsupp.sum_single m)
      rw [hprod, coeff_monomial]
    · push Not at hsupp
      obtain ⟨v, hv, hnot⟩ := hsupp
      have hv0 : φ (X v) ^ m v = 0 := by
        have hmpos : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hφv : φ (X v) = 0 := by
          rcases v with s | (r | s)
          · simp [φ]
          · simp [φ]
          · exact absurd rfl (hnot s)
        rw [hφv, zero_pow hmpos]
      rw [Finset.prod_eq_zero hv hv0]
      have hne : m ≠ m₀ := by
        intro heq
        subst heq
        have hv_mem := Finsupp.mem_support_iff.mp hv
        rw [finsupp_finset_sum_apply] at hv_mem
        rcases v with s | (r | s)
        · exact hv_mem (Finset.sum_eq_zero fun t _ => by simp)
        · exact hv_mem (Finset.sum_eq_zero fun t _ => by simp)
        · exact hnot s rfl
      simp [hne]
  have hlhs : (φ (jacobianDetPoly N)).coeff m₀ = (jacobianDetPoly N).coeff m₀ := by
    conv_lhs => rw [(jacobianDetPoly N).as_sum]
    rw [map_sum φ]
    change (lcoeff ℤ m₀) (∑ m ∈ (jacobianDetPoly N).support,
        φ (monomial m ((jacobianDetPoly N).coeff m))) = (jacobianDetPoly N).coeff m₀
    rw [map_sum]
    have hterm : ∀ m ∈ (jacobianDetPoly N).support,
        (lcoeff ℤ m₀) (φ (monomial m ((jacobianDetPoly N).coeff m))) =
          if m = m₀ then (jacobianDetPoly N).coeff m else 0 := by
      intro m _
      have hsm : monomial m ((jacobianDetPoly N).coeff m) =
          (jacobianDetPoly N).coeff m • monomial m (1 : ℤ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      change (φ (monomial m ((jacobianDetPoly N).coeff m))).coeff m₀ = _
      rw [hsm, map_zsmul, coeff_smul, hφ_mon m]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  rw [← hlhs, hφ_det, coeff_monomial, ite_eq_left rfl]

/-- **Coefficient criterion for natural-number coefficients** (the case of natural-number
coefficients of Craciun–Feinberg 2005, Theorem 3.3). Let `N` be a network whose complexes have
natural-number coefficients, with finitely many species and reactions, with no reaction from a
complex to itself and at most one reaction between two complexes, operated with an outflow
reaction for every species. Then `N` is injective if and only if every coefficient of the
Jacobian determinant `det (∂p_N/∂c)`, expanded as a polynomial in the concentrations and the rate
constants, is nonnegative.

Source: G. Craciun, M. Feinberg, SIAM J. Appl. Math. 65 (2005) 1526–1546, Theorem 3.3. -/
theorem isInjective_iff_coeff_jacobianDet_nonneg [Fintype S] [DecidableEq S]
    [Fintype ρ] (hloop : ∀ r, N.src r ≠ N.prod r)
    (hsimple : Function.Injective fun r => (N.src r, N.prod r)) :
    IsInjective N ↔ ∀ m, 0 ≤ (jacobianDetPoly N).coeff m := by
  classical
  rw [isInjective_iff_jacobianDet_ne_zero N hloop hsimple]
  constructor
  · -- (⇒) If `aeval (c, k) (jacobianDetPoly N) ≠ 0` on the positive orthant, then it is `> 0`
    -- everywhere on the positive orthant, and the multi-affine expansion yields `0 ≤ coeff m`.
    intro hne
    -- Step 1: `aeval (c, k) (jacobianDetPoly N) > 0` for all `c > 0, k > 0`
    have hpos : ∀ (c : S → ℝ) (k : ρ ⊕ S → ℝ), (∀ s, 0 < c s) → (∀ i, 0 < k i) →
        0 < aeval (Sum.elim c k) (jacobianDetPoly N) := by
      intro c k hc hk
      -- Continuous curve `g(t) = aeval (c, (t • k_inl, k_inr)) (jacobianDetPoly N)` on `[0, 1]`
      let g : ℝ → ℝ := fun t =>
        aeval (Sum.elim c (Sum.elim (fun r => t * k (.inl r)) (fun s => k (.inr s))))
          (jacobianDetPoly N)
      have hg_cont : Continuous g := by
        unfold g
        rw [(jacobianDetPoly N).as_sum]
        simp only [map_sum, aeval_monomial, eq_intCast]
        have hsum : ∀ (s : Finset (S ⊕ (ρ ⊕ S) →₀ ℕ)) (F : (S ⊕ (ρ ⊕ S) →₀ ℕ) → ℝ → ℝ),
            (∀ m ∈ s, Continuous (F m)) → Continuous (fun t => ∑ m ∈ s, F m t) := by
          intro s F hF
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hF a (Finset.mem_insert_self a s)).add
              (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))
        have hprod : ∀ (s : Finset (S ⊕ (ρ ⊕ S))) (F : (S ⊕ (ρ ⊕ S)) → ℝ → ℝ),
            (∀ v ∈ s, Continuous (F v)) → Continuous (fun t => ∏ v ∈ s, F v t) := by
          intro s F hF
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hF a (Finset.mem_insert_self a s)).mul
              (ih fun v hv => hF v (Finset.mem_insert_of_mem hv))
        refine hsum _ _ fun m _ => continuous_const.mul (hprod _ _ fun v _ => ?_)
        rcases v with s | (r | s)
        · exact continuous_const.pow _
        · exact (continuous_id.mul continuous_const).pow _
        · exact continuous_const.pow _
      have hg0 : 0 < g 0 := by
        have h0 : g 0 = ∏ s : S, k (.inr s) := by
          dsimp only [g]
          simpa using aeval_jacobianDetPoly_zero_true N c (fun s => k (.inr s))
        rw [h0]
        exact Finset.prod_pos fun s _ => hk (.inr s)
      have hg_ne : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t ≠ 0 := fun t ht => by
        refine hne c (Sum.elim (fun r => t * k (.inl r)) (fun s => k (.inr s))) hc ?_
        rintro (r | s)
        · exact mul_pos ht.1 (hk (.inl r))
        · exact hk (.inr s)
      have hg1_pos : 0 < g 1 := by
        by_contra hle
        push Not at hle
        have hlt : g 1 < 0 := lt_of_le_of_ne hle (hg_ne 1 ⟨zero_lt_one, le_rfl⟩)
        obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
          hg_cont.continuousOn ⟨hlt.le, hg0.le⟩
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
          rw [← h0] at ht0; linarith
        exact hg_ne t ⟨ht_pos, ht.2⟩ ht0
      have hg1_eq : g 1 = aeval (Sum.elim c k) (jacobianDetPoly N) := by
        dsimp only [g]
        congr 2
        funext x
        rcases x with s | (r | s) <;> simp
      rwa [← hg1_eq]
    -- Step 2: Use multi-affine expansion of `(∏ s, X (.inl s)) * jacobianDetPoly N`
    obtain ⟨d, hd_exp⟩ := det_scaledJacMatrix_expansion N
    -- Every `d I` is `≥ 0` by evaluating at `c = 1`, `k_i = 1` (`i ∈ I`), `k_i = ε → 0⁺` (`i ∉ I`)
    have hd_nonneg : ∀ I ∈ Finset.powersetCard (Fintype.card S) (Finset.univ : Finset (ρ ⊕ S)),
        0 ≤ d I := by
      intro I₀ hI₀
      let c1 : S → ℝ := fun _ => 1
      let kε : ℝ → ρ ⊕ S → ℝ := fun ε i => if i ∈ I₀ then 1 else ε
      have heval : ∀ ε : ℝ,
          aeval (Sum.elim c1 (kε ε)) ((∏ s : S, X (.inl s)) * jacobianDetPoly N) =
            (d I₀ : ℝ) +
              ∑ I ∈ (Finset.powersetCard (Fintype.card S) Finset.univ).erase I₀,
                (d I : ℝ) * ε ^ (I \ I₀).card := by
        intro ε
        rw [hd_exp, map_sum]
        have hterm : ∀ I ∈ Finset.powersetCard (Fintype.card S) (Finset.univ : Finset (ρ ⊕ S)),
            aeval (Sum.elim c1 (kε ε)) (monomial (∑ i ∈ I, idxExp N i) (d I)) =
              (d I : ℝ) * ε ^ (I \ I₀).card := by
          intro I _
          rw [aeval_monomial, eq_intCast]
          congr 1
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fintype.prod_sum_type]
          have h1 : (∏ s : S, (Sum.elim c1 (kε ε) (.inl s)) ^ ((∑ i ∈ I, idxExp N i) (.inl s))) =
              1 := Finset.prod_eq_one fun s _ => by simp [c1]
          rw [h1, one_mul]
          have h2 : ∀ i : ρ ⊕ S,
              (Sum.elim c1 (kε ε) (.inr i)) ^ ((∑ j ∈ I, idxExp N j) (.inr i)) =
                if i ∈ I \ I₀ then ε else 1 := by
            intro i
            rw [Sum.elim_inr, sum_idxExp_inr]
            by_cases hiI : i ∈ I <;> by_cases hiI₀ : i ∈ I₀ <;>
              simp [kε, hiI, hiI₀, Finset.mem_sdiff]
          simp_rw [h2]
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hI₀]
        simp
      have hpos_ε : ∀ ε > 0,
          0 < (d I₀ : ℝ) +
            ∑ I ∈ (Finset.powersetCard (Fintype.card S) Finset.univ).erase I₀,
              (d I : ℝ) * ε ^ (I \ I₀).card := by
        intro ε hε
        rw [← heval ε, map_mul, map_prod]
        have hc1 : (∏ s : S,
            aeval (Sum.elim c1 (kε ε)) (X (Sum.inl s) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ)) = 1 :=
          Finset.prod_eq_one fun s _ => by simp [c1]
        rw [hc1, one_mul]
        exact hpos c1 (kε ε) (fun _ => zero_lt_one) (fun i => by
          dsimp only [kε]; split_ifs <;> linarith)
      -- As `ε → 0⁺`, every `I ≠ I₀` of the same card has `|I \ I₀| ≥ 1`, so `ε^|I \ I₀| → 0`
      have hlim : Filter.Tendsto (fun ε : ℝ =>
          (d I₀ : ℝ) +
            ∑ I ∈ (Finset.powersetCard (Fintype.card S) Finset.univ).erase I₀,
              (d I : ℝ) * ε ^ (I \ I₀).card) (nhdsWithin 0 (Set.Ioi 0)) (nhds (d I₀ : ℝ)) := by
        have hzero : Filter.Tendsto (fun ε : ℝ =>
            ∑ I ∈ (Finset.powersetCard (Fintype.card S) Finset.univ).erase I₀,
              (d I : ℝ) * ε ^ (I \ I₀).card) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have ht_sum : ∀ (s : Finset (Finset (ρ ⊕ S))),
              (∀ I ∈ s, Filter.Tendsto (fun ε : ℝ => (d I : ℝ) * ε ^ (I \ I₀).card)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
              Filter.Tendsto (fun ε : ℝ => ∑ I ∈ s, (d I : ℝ) * ε ^ (I \ I₀).card)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              simpa using (hs a (Finset.mem_insert_self a s)).add
                (ih fun I hI => hs I (Finset.mem_insert_of_mem hI))
          refine ht_sum _ fun I hI => ?_
          have hcard_pos : 0 < (I \ I₀).card := by
            rw [Finset.card_pos, Finset.sdiff_nonempty]
            intro hsub
            have heq : I = I₀ := Finset.eq_of_subset_of_card_le hsub (by
              rw [(Finset.mem_powersetCard.mp (Finset.mem_of_mem_erase hI)).2,
                (Finset.mem_powersetCard.mp hI₀).2])
            exact (Finset.ne_of_mem_erase hI) heq
          have hp : Filter.Tendsto (fun ε : ℝ => ε ^ (I \ I₀).card)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have h1 := ((continuous_pow (I \ I₀).card).tendsto (0 : ℝ)).mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            simpa [zero_pow hcard_pos.ne'] using h1
          simpa using hp.const_mul (d I : ℝ)
        simpa using tendsto_const_nhds.add hzero
      have hge0 : (0 : ℝ) ≤ (d I₀ : ℝ) :=
        ge_of_tendsto hlim
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (hpos_ε ε hε).le)
      exact_mod_cast hge0
    -- Step 3: Extract `coeff m` of `jacobianDetPoly N` from the shifted expansion
    intro m
    set m1 : S ⊕ (ρ ⊕ S) →₀ ℕ := ∑ s : S, Finsupp.single (Sum.inl s) 1
    have hshift : ((∏ s : S, X (Sum.inl s)) * jacobianDetPoly N).coeff (m1 + m) =
        (jacobianDetPoly N).coeff m := by
      have hprod : (∏ s : S, (X (Sum.inl s) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ)) =
          monomial m1 (1 : ℤ) := by
        change (∏ s : S, monomial (Finsupp.single (Sum.inl s) 1) (1 : ℤ)) = _
        exact (monomial_sum_one Finset.univ (fun s => Finsupp.single (Sum.inl s) 1)).symm
      rw [hprod, coeff_monomial_mul, one_mul]
    rw [← hshift, hd_exp, coeff_sum]
    refine Finset.sum_nonneg fun I hI => ?_
    rw [coeff_monomial]
    split_ifs
    · exact hd_nonneg I hI
    · exact le_rfl
  · -- (⇐) If every coefficient is `≥ 0`, then since the outflow monomial has coefficient `1 > 0`,
    -- `aeval (c, k) (jacobianDetPoly N) ≥ ∏ s, k (inr s) > 0` for all `c > 0, k > 0`.
    intro hnn c k hc hk
    set m₀ : S ⊕ (ρ ⊕ S) →₀ ℕ := ∑ s : S, Finsupp.single (.inr (.inr s)) 1
    have hm₀_coeff : (jacobianDetPoly N).coeff m₀ = 1 := coeff_outflow_jacobianDetPoly N
    have hm₀_mem : m₀ ∈ (jacobianDetPoly N).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hm₀_coeff]; exact one_ne_zero)
    have hpos_val : 0 < aeval (Sum.elim c k) (jacobianDetPoly N) := by
      rw [(jacobianDetPoly N).as_sum, map_sum]
      have hterm_nn : ∀ m ∈ (jacobianDetPoly N).support,
          0 ≤ aeval (Sum.elim c k) (monomial m ((jacobianDetPoly N).coeff m)) := by
        intro m _
        rw [aeval_monomial, eq_intCast]
        refine mul_nonneg (by exact_mod_cast hnn m) ?_
        refine Finset.prod_nonneg fun v _ => pow_nonneg ?_ _
        rcases v with s | i
        · exact (hc s).le
        · exact (hk i).le
      have hterm_pos : 0 < aeval (Sum.elim c k) (monomial m₀ ((jacobianDetPoly N).coeff m₀)) := by
        rw [hm₀_coeff, aeval_monomial, map_one, one_mul]
        refine Finset.prod_pos fun v _ => pow_pos ?_ _
        rcases v with s | i
        · exact hc s
        · exact hk i
      exact Finset.sum_pos' hterm_nn ⟨m₀, hm₀_mem, hterm_pos⟩
    exact hpos_val.ne'

end Theorem33

end WantedExt.Biology.Biophysics.InjectivityCriterionWanted
