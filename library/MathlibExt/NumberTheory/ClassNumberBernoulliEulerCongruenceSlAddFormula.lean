/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MathlibExt.NumberTheory.JacobiSum.CubicCharacter
public import Mathlib.RingTheory.Trace.Defs
public import MathlibExt.NumberTheory.ArcSlSubstSl
public import MathlibExt.NumberTheory.SlHurwitzNumbers
public import
  MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma

import MathlibExt.RingTheory.MvPowerSeries.PDerivSubst
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Addition formula for the Eisenstein function Sl

`MetaMathlibExt.sl_add_formula` gives the addition identity and its correction series
with coefficients in the integers with 3 inverted (ℤ[1/3]).
-/

namespace MetaMathlibExt

open MvPowerSeries

private theorem cubic_conservation (S C : PowerSeries ℚ)
    (hS : PowerSeries.derivative S = C ^ 2)
    (hC : PowerSeries.derivative C = -(S ^ 2))
    (hS0 : PowerSeries.constantCoeff S = 0)
    (hC0 : PowerSeries.constantCoeff C = 1) : S ^ 3 + C ^ 3 = 1 := by
  apply PowerSeries.derivative.ext
  · simp only [map_add, PowerSeries.derivative_pow, hS, hC, PowerSeries.derivative_one]
    ring
  · simp [hS0, hC0]

private theorem difference_ext (f g : MvPowerSeries (Fin 2) ℚ)
    (hf : pderiv 0 f = pderiv 1 f) (hg : pderiv 0 g = pderiv 1 g)
    (h0 : rescale ![1, 0] f = rescale ![1, 0] g) : f = g := by
  classical
  ext e
  induction he1 : e 1 using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hk : k = 0
    · have he : e 1 = 0 := he1.trans hk
      have h := congrArg (coeff e) h0
      simpa [coeff_rescale, Finsupp.prod_fintype, Fin.prod_univ_two, he] using h
    · let d := e - Finsupp.single 1 1
      have hle : Finsupp.single 1 1 ≤ e := by
        intro i
        fin_cases i <;> simp_all
        omega
      have hd : d + Finsupp.single 1 1 = e := tsub_add_cancel_of_le hle
      have hi : (d + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 < k := by
        simp [d, Finsupp.coe_tsub, he1]
        omega
      have heq := ih _ hi (d + Finsupp.single 0 1) rfl
      have hF := congrArg (coeff d) hf
      have hG := congrArg (coeff d) hg
      simp only [coeff_pderiv, hd] at hF hG
      rw [heq] at hF
      have hne : (d 1 : ℚ) + 1 ≠ 0 := by positivity
      exact mul_right_cancel₀ hne (hF.symm.trans hG)

private theorem rescale_subst (f : PowerSeries ℚ) (a : MvPowerSeries (Fin 2) ℚ)
    (ha : PowerSeries.HasSubst a) (r : Fin 2 → ℚ) :
    rescale r (f.subst a) = f.subst (rescale r a) := by
  simp only [rescale_eq_subst, PowerSeries.subst_def]
  exact subst_comp_subst_apply ha.const (HasSubst.smul_X r) f

private theorem rescale_X (r : Fin 2 → ℚ) (i : Fin 2) :
    rescale r (X i) = C (r i) * X i := by
  rw [rescale_eq_subst, subst_X (HasSubst.smul_X r)]
  exact smul_eq_C_mul _ _

private theorem algebraic_addition {A : Type*} [CommRing A] (a b c d : A)
    (hc : a ^ 3 + c ^ 3 = 1) (hd : b ^ 3 + d ^ 3 = 1) :
    (a * d ^ 2 + b * c ^ 2 - a ^ 2 * b ^ 2 * c * d) * (a * d ^ 2 - b * c ^ 2) =
      (a ^ 2 * d - b ^ 2 * c) * (1 - a ^ 3 * b ^ 3) := by
  linear_combination (a ^ 2 * b ^ 3 * d - b ^ 2 * c) * hc +
    (a ^ 2 * d - a ^ 3 * b ^ 2 * c) * hd

private theorem addition_constant {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (a b c d u : A)
    (ha : D a = c ^ 2) (hb : D b = -(d ^ 2))
    (hc : D c = -(a ^ 2)) (hd : D d = b ^ 2)
    (hac : a ^ 3 + c ^ 3 = 1) (hbd : b ^ 3 + d ^ 3 = 1)
    (hu : (1 - a ^ 3 * b ^ 3) * u = 1) :
    D ((a * d ^ 2 + b * c ^ 2 - a ^ 2 * b ^ 2 * c * d) * u) = 0 := by
  let N := a * d ^ 2 + b * c ^ 2 - a ^ 2 * b ^ 2 * c * d
  let B := 1 - a ^ 3 * b ^ 3
  have hW : D N * B - N * D B = 0 := by
    dsimp [N, B]
    simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, ha, hb, hc, hd]
    linear_combination
      (-2 * a * b ^ 2 * d + 3 * a ^ 2 * b ^ 4 * c - a ^ 4 * b ^ 5 * d) * hac +
      (2 * a ^ 2 * b * c - 3 * a ^ 4 * b ^ 2 * d + a ^ 5 * b ^ 4 * c) * hbd
  have hU : B * u = 1 := hu
  have hDU := congrArg D hU
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul] at hDU
  change D (N * u) = 0
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination u ^ 2 * hW + N * u * hDU - (D N * u + N * D u) * hU

private theorem rational_addition (S C : PowerSeries ℚ)
    (hS : PowerSeries.derivative S = C ^ 2)
    (hC : PowerSeries.derivative C = -(S ^ 2))
    (hS0 : PowerSeries.constantCoeff S = 0)
    (hC0 : PowerSeries.constantCoeff C = 1) :
    let a := S.subst (X 0 : MvPowerSeries (Fin 2) ℚ)
    let b := S.subst (X 1 : MvPowerSeries (Fin 2) ℚ)
    let c := C.subst (X 0 : MvPowerSeries (Fin 2) ℚ)
    let d := C.subst (X 1 : MvPowerSeries (Fin 2) ℚ)
    S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) * (1 - a ^ 3 * b ^ 3) =
      a * d ^ 2 + b * c ^ 2 - a ^ 2 * b ^ 2 * c * d := by
  classical
  dsimp only
  let a := S.subst (X 0 : MvPowerSeries (Fin 2) ℚ)
  let b := S.subst (X 1 : MvPowerSeries (Fin 2) ℚ)
  let c := C.subst (X 0 : MvPowerSeries (Fin 2) ℚ)
  let d := C.subst (X 1 : MvPowerSeries (Fin 2) ℚ)
  let N := a * d ^ 2 + b * c ^ 2 - a ^ 2 * b ^ 2 * c * d
  let B := 1 - a ^ 3 * b ^ 3
  let T := N * B⁻¹
  let δ : Derivation ℚ (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ) :=
    pderiv 0 - pderiv 1
  have hδ₀ (f : PowerSeries ℚ) :
      δ (f.subst (X 0)) = (PowerSeries.derivative f).subst (X 0) := by
    simp [δ, pderiv_subst, pderiv_X_of_ne]
  have hδ₁ (f : PowerSeries ℚ) :
      δ (f.subst (X 1)) = -((PowerSeries.derivative f).subst (X 1)) := by
    simp [δ, pderiv_subst, pderiv_X_of_ne]
  have ha : δ a = c ^ 2 := by
    rw [hδ₀, hS, PowerSeries.subst_pow (.X 0)]
  have hb : δ b = -(d ^ 2) := by
    rw [hδ₁, hS, PowerSeries.subst_pow (.X 1)]
  have hc : δ c = -(a ^ 2) := by
    rw [hδ₀, hC, ← PowerSeries.coe_substAlgHom (.X 0), map_neg, map_pow,
      PowerSeries.coe_substAlgHom]
  have hd : δ d = b ^ 2 := by
    rw [hδ₁, hC, ← PowerSeries.coe_substAlgHom (.X 1), map_neg, map_pow, neg_neg,
      PowerSeries.coe_substAlgHom]
  have hcube (i : Fin 2) :
      (S.subst (X i : MvPowerSeries (Fin 2) ℚ)) ^ 3 + (C.subst (X i)) ^ 3 = 1 := by
    have h := congrArg (PowerSeries.substAlgHom (R := ℚ)
      (PowerSeries.HasSubst.X (S := ℚ) i)) (cubic_conservation S C hS hC hS0 hC0)
    simpa only [map_add, map_pow, map_one, PowerSeries.coe_substAlgHom] using h
  have hB : constantCoeff B = 1 := by
    simp [B, a, b, PowerSeries.constantCoeff_subst_of_constantCoeff_zero, hS0]
  have hBI : B * B⁻¹ = 1 := MvPowerSeries.mul_inv_cancel (h := by rw [hB]; norm_num)
  have hT : pderiv 0 T = pderiv 1 T := by
    apply sub_eq_zero.mp
    exact addition_constant δ a b c d B⁻¹ ha hb hc hd (hcube 0) (hcube 1) hBI
  have hsum : pderiv 0 (S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ)) =
      pderiv 1 (S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ)) := by
    simp [pderiv_subst, pderiv_X_of_ne]
  have hr₀ (f : PowerSeries ℚ) :
      rescale ![1, 0] (f.subst (X 0 : MvPowerSeries (Fin 2) ℚ)) = f.subst (X 0) := by
    rw [rescale_subst f _ (.X 0)]
    simp [rescale_X]
  have hr₁ (f : PowerSeries ℚ) :
      rescale ![1, 0] (f.subst (X 1 : MvPowerSeries (Fin 2) ℚ)) =
        MvPowerSeries.C (PowerSeries.constantCoeff f) := by
    rw [rescale_subst f _ (.X 1)]
    simp [rescale_X, PowerSeries.subst_zero_eq_C_constantCoeff]
  have hrB : rescale ![1, 0] B = 1 := by simp [B, a, b, hr₀, hr₁, hS0]
  have hrI : rescale ![1, 0] B⁻¹ = 1 := by
    have h := congrArg (rescale ![1, 0]) hBI
    simpa only [map_mul, hrB, one_mul, map_one] using h
  have hrT : rescale ![1, 0] T = a := by
    simp [T, N, a, b, c, d, hr₀, hr₁, hS0, hC0, hrI]
  have hrSum : rescale ![1, 0] (S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ)) = a := by
    rw [rescale_subst S _ ((PowerSeries.HasSubst.X 0).add (.X 1))]
    simp [rescale_X, a]
  have hEq := difference_ext T _ hT hsum (hrT.trans hrSum.symm)
  change S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) * B = N
  rw [← hEq]
  dsimp [T]
  calc N * B⁻¹ * B = N * (B * B⁻¹) := by ring
    _ = N := by rw [hBI, mul_one]

private theorem exists_cubic_root (R : Type*) [CommRing R] (h3 : IsUnit (3 : R)) :
    ∃ H : PowerSeries R, PowerSeries.constantCoeff H = 1 ∧
      H ^ 3 = 1 - PowerSeries.X ^ 3 ∧ 3 ≤ PowerSeries.order (H - 1) := by
  let P : PowerSeries R := PowerSeries.X ^ 3 + PowerSeries.C 3 * PowerSeries.X ^ 2 +
    PowerSeries.C 3 * PowerSeries.X
  have hP0 : PowerSeries.constantCoeff P = 0 := by simp [P]
  have hP1 : PowerSeries.coeff 1 P = 3 := by
    simp [P, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
  have hPunit : IsUnit (PowerSeries.coeff 1 P) := hP1.symm ▸ h3
  let Q := P.substInvOfIsUnit hPunit
  have hQ0 : PowerSeries.constantCoeff Q = 0 := PowerSeries.constantCoeff_substInvOfIsUnit _ _
  have hQ : P.subst Q = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_right P hP0 hPunit
  have hpoly : P = (1 + PowerSeries.X) ^ 3 - 1 := by
    dsimp [P]
    simp only [map_ofNat]
    ring
  have hQcube : (1 + Q) ^ 3 = 1 + PowerSeries.X := by
    rw [hpoly, ← PowerSeries.coe_substAlgHom
      (PowerSeries.HasSubst.of_constantCoeff_zero' hQ0), map_sub, map_pow, map_add,
      map_one, PowerSeries.substAlgHom_X] at hQ
    linear_combination hQ
  let a : PowerSeries R := -(PowerSeries.X ^ 3)
  have ha : PowerSeries.constantCoeff a = 0 := by simp [a]
  let H := 1 + Q.subst a
  refine ⟨H, ?_, ?_, ?_⟩
  · change PowerSeries.constantCoeff (1 + Q.subst a) = 1
    rw [map_add, map_one, add_eq_left, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha]
    simpa using hQ0
  · have h := congrArg (PowerSeries.substAlgHom (R := R)
      (PowerSeries.HasSubst.of_constantCoeff_zero' ha)) hQcube
    simpa only [map_pow, map_add, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom, H, a, sub_eq_add_neg] using h
  · have h : H - 1 = Q.subst a := by dsimp [H]; ring
    rw [h]
    refine le_trans ?_ (PowerSeries.le_order_subst_right' ha hQ0)
    rw [PowerSeries.order_eq_order]
    dsimp [a]
    rw [order_neg]
    exact le_order_pow_of_constantCoeff_eq_zero 3 (by simp [PowerSeries.X])

private theorem order_mul_ge {R : Type*} [CommRing R]
    {f g : MvPowerSeries (Fin 2) R} {n m : ℕ∞} (hf : n ≤ f.order) (hg : m ≤ g.order) :
    n + m ≤ (f * g).order := (add_le_add hf hg).trans le_order_mul

private theorem order_add_ge {R : Type*} [CommRing R]
    {f g : MvPowerSeries (Fin 2) R} {n : ℕ∞} (hf : n ≤ f.order) (hg : n ≤ g.order) :
    n ≤ (f + g).order := (le_min hf hg).trans min_order_le_add

private theorem integral_correction {R : Type*} [CommRing R] (H : PowerSeries R)
    (hH : 3 ≤ PowerSeries.order (H - 1)) :
    ∃ F : MvPowerSeries (Fin 2) R, 4 ≤ F.order ∧
      (X 0 + X 1 + F) * (1 - X 0 ^ 3 * X 1 ^ 3) =
        X 0 * (H.subst (X 1)) ^ 2 + X 1 * (H.subst (X 0)) ^ 2 -
          X 0 ^ 2 * X 1 ^ 2 * H.subst (X 0) * H.subst (X 1) := by
  let x : MvPowerSeries (Fin 2) R := X 0
  let y : MvPowerSeries (Fin 2) R := X 1
  let c := H.subst x
  let d := H.subst y
  let B := 1 - x ^ 3 * y ^ 3
  let I := invOfUnit B 1
  have hBI : B * I = 1 := mul_invOfUnit B 1 (by simp [B, x, y])
  let E := x * ((d - 1) * (d + 1)) + y * ((c - 1) * (c + 1)) -
    x ^ 2 * y ^ 2 * c * d + (x + y) * (x ^ 3 * y ^ 3)
  refine ⟨E * I, ?_, ?_⟩
  · have hx (i : Fin 2) : (1 : ℕ∞) ≤ (X i : MvPowerSeries (Fin 2) R).order :=
      one_le_order_iff_constCoeff_eq_zero.mpr (by simp)
    have hp (i : Fin 2) (k : ℕ) : (k : ℕ∞) ≤ (X i ^ k : MvPowerSeries (Fin 2) R).order :=
      le_order_pow_of_constantCoeff_eq_zero k (by simp)
    have hc (i : Fin 2) : (3 : ℕ∞) ≤ (H.subst (X i : MvPowerSeries (Fin 2) R) - 1).order := by
      have he : H.subst (X i : MvPowerSeries (Fin 2) R) - 1 = (H - 1).subst (X i) := by
        rw [← PowerSeries.coe_substAlgHom (.X i), map_sub, map_one]
      rw [he]
      exact hH.trans (PowerSeries.le_order_subst_left (by simp))
    have hfirst : (4 : ℕ∞) ≤ (x * ((d - 1) * (d + 1)) +
        y * ((c - 1) * (c + 1))).order := by
      apply order_add_ge
      · convert order_mul_ge (hx 0)
          (order_mul_ge (hc 1) (show 0 ≤ (d + 1).order from zero_le)) using 1
        norm_num
      · convert order_mul_ge (hx 1)
          (order_mul_ge (hc 0) (show 0 ≤ (c + 1).order from zero_le)) using 1
        norm_num
    have hsecond : (4 : ℕ∞) ≤ (-(x ^ 2 * y ^ 2 * c * d)).order := by
      rw [order_neg]
      convert order_mul_ge
        (order_mul_ge (order_mul_ge (hp 0 2) (hp 1 2)) (show 0 ≤ c.order from zero_le))
        (show 0 ≤ d.order from zero_le) using 1
      norm_num
    have hthird : (4 : ℕ∞) ≤ ((x + y) * (x ^ 3 * y ^ 3)).order := by
      have h := order_mul_ge (show 0 ≤ (x + y).order from zero_le) (order_mul_ge (hp 0 3) (hp 1 3))
      exact le_trans (by norm_num) h
    have hE : (4 : ℕ∞) ≤ E.order := by
      simpa only [E, sub_eq_add_neg] using order_add_ge (order_add_ge hfirst hsecond) hthird
    simpa using order_mul_ge hE (show 0 ≤ I.order from zero_le)
  · change (x + y + E * I) * B = x * d ^ 2 + y * c ^ 2 - x ^ 2 * y ^ 2 * c * d
    calc
      (x + y + E * I) * B = (x + y) * B + E * (B * I) := by ring
      _ = (x + y) * B + E := by rw [hBI, mul_one]
      _ = _ := by dsimp [B, E]; ring

private theorem cube_root_unique {σ : Type*} (f g : MvPowerSeries σ ℚ)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (h : f ^ 3 = g ^ 3) : f = g := by
  have hn : f ^ 2 + f * g + g ^ 2 ≠ 0 := by
    intro hz
    have hz' := congrArg constantCoeff hz
    norm_num [hf, hg] at hz'
  have hp : (f - g) * (f ^ 2 + f * g + g ^ 2) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)

private theorem subst_single (f : PowerSeries ℚ)
    (w : Fin 2 → MvPowerSeries (Fin 2) ℚ) (hw : HasSubst w) (i : Fin 2) :
    (f.subst (X i : MvPowerSeries (Fin 2) ℚ)).subst w = f.subst (w i) := by
  change subst w (subst (fun _ : Unit => X i) f) = _
  rw [subst_comp_subst_apply (PowerSeries.HasSubst.X i).const hw]
  simp only [subst_X hw]
  rfl


/-- **Addition formula for the Eisenstein function Sl.** Let $\mathrm{Sl}, \mathrm{Cl}$ be formal
power series in $\mathbb{Q}[[u]]$ with $\mathrm{Sl}' = \mathrm{Cl}^2$,
$\mathrm{Cl}' = -\mathrm{Sl}^2$, $\mathrm{Sl}(0) = 0$ and $\mathrm{Cl}(0) = 1$. In the ring
$\mathbb{Q}[[u, v]]$ of formal power series in two variables,
$$\mathrm{Sl}(u + v)\bigl(\mathrm{Sl}(u)\,\mathrm{Cl}(v)^2 - \mathrm{Sl}(v)\,\mathrm{Cl}(u)^2\bigr)
= \mathrm{Sl}(u)^2\,\mathrm{Cl}(v) - \mathrm{Sl}(v)^2\,\mathrm{Cl}(u),$$
and there is a power series $F \in \mathbb{Q}[[x, y]]$, with every coefficient in $\mathbb{Z}[1/3]$
and no terms of total degree below $4$, such that
$\mathrm{Sl}(u + v) = \mathrm{Sl}(u) + \mathrm{Sl}(v) + F(\mathrm{Sl}(u), \mathrm{Sl}(v))$.

The four conditions determine $\mathrm{Sl}$ and $\mathrm{Cl}$ uniquely: they are the Taylor series
at $0$ of the Eisenstein elliptic functions of the source. The first identity is the addition
formula $\mathrm{Sl}(u + v) = \frac{\mathrm{Sl}(u)^2 \mathrm{Cl}(v) - \mathrm{Sl}(v)^2
\mathrm{Cl}(u)}{\mathrm{Sl}(u) \mathrm{Cl}(v)^2 - \mathrm{Sl}(v) \mathrm{Cl}(u)^2}$ with its
denominator cleared. The arXiv version of the source (arXiv:2204.04425) has the exponent $2$ in
place of $4$; every term of $\mathrm{Sl}(u + v) - \mathrm{Sl}(u) - \mathrm{Sl}(v)$ has total
degree $\equiv 1 \pmod 3$.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 4
(`integers-2026-A112-lem-4`). -/
public theorem sl_add_formula (S C : PowerSeries ℚ)
    (hS : PowerSeries.derivative (R := ℚ) S = C ^ 2)
    (hC : PowerSeries.derivative (R := ℚ) C = -(S ^ 2))
    (hS0 : PowerSeries.constantCoeff S = 0) (hC0 : PowerSeries.constantCoeff C = 1) :
    let su : MvPowerSeries (Fin 2) ℚ := S.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)
    let sv : MvPowerSeries (Fin 2) ℚ := S.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)
    let cu : MvPowerSeries (Fin 2) ℚ := C.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)
    let cv : MvPowerSeries (Fin 2) ℚ := C.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)
    let suv : MvPowerSeries (Fin 2) ℚ :=
      S.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)
    suv * (su * cv ^ 2 - sv * cu ^ 2) = su ^ 2 * cv - sv ^ 2 * cu ∧
      ∃ F : MvPowerSeries (Fin 2) ℚ,
        (∀ e, ∃ (a : ℤ) (k : ℕ), MvPowerSeries.coeff e F = a / 3 ^ k) ∧
        (∀ e : Fin 2 →₀ ℕ, e.degree < 4 → MvPowerSeries.coeff e F = 0) ∧
        suv = su + sv + F.subst ![su, sv]
    := by
  classical
  dsimp only
  let a := S.subst (X 0 : MvPowerSeries (Fin 2) ℚ)
  let b := S.subst (X 1 : MvPowerSeries (Fin 2) ℚ)
  let c := C.subst (X 0 : MvPowerSeries (Fin 2) ℚ)
  let d := C.subst (X 1 : MvPowerSeries (Fin 2) ℚ)
  let B := 1 - a ^ 3 * b ^ 3
  let N := a * d ^ 2 + b * c ^ 2 - a ^ 2 * b ^ 2 * c * d
  let T := S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ)
  have hT : T * B = N := rational_addition S C hS hC hS0 hC0
  have hB0 : constantCoeff B = 1 := by
    simp [B, a, b, PowerSeries.constantCoeff_subst_of_constantCoeff_zero, hS0]
  have hBne : B ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hB0] at this
  have hcube (i : Fin 2) :
      (S.subst (X i : MvPowerSeries (Fin 2) ℚ)) ^ 3 + (C.subst (X i)) ^ 3 = 1 := by
    have h := congrArg (PowerSeries.substAlgHom (R := ℚ)
      (PowerSeries.HasSubst.X (S := ℚ) i)) (cubic_conservation S C hS hC hS0 hC0)
    simpa only [map_add, map_pow, map_one, PowerSeries.coe_substAlgHom] using h
  constructor
  · change T * (a * d ^ 2 - b * c ^ 2) = a ^ 2 * d - b ^ 2 * c
    apply mul_right_cancel₀ hBne
    calc
      T * (a * d ^ 2 - b * c ^ 2) * B = (T * B) * (a * d ^ 2 - b * c ^ 2) := by ring
      _ = N * (a * d ^ 2 - b * c ^ 2) := by rw [hT]
      _ = (a ^ 2 * d - b ^ 2 * c) * B := algebraic_addition a b c d (hcube 0) (hcube 1)
  · let R := Localization.Away (3 : ℤ)
    have h3 : IsUnit (3 : R) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit (S := R) (3 : ℤ))
    obtain ⟨H, hH0, hHcube, hHorder⟩ := exists_cubic_root R h3
    obtain ⟨F₀, hForder, hF₀⟩ := integral_correction H hHorder
    let φ : R →+* ℚ := IsLocalization.Away.lift (3 : ℤ)
      (g := Int.castRingHom ℚ) (by norm_num)
    let F := F₀.map φ
    let Hq := H.map φ
    have hHq0 : PowerSeries.constantCoeff Hq = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hH0, map_one]
    have hHqcube : Hq ^ 3 = 1 - PowerSeries.X ^ 3 := by
      have h := congrArg (PowerSeries.map φ) hHcube
      simpa [Hq] using h
    have hHC : Hq.subst S = C := by
      apply cube_root_unique
      · rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hS0]
        simpa using hHq0
      · simpa only [PowerSeries.constantCoeff_eq] using hC0
      · have h := congrArg (PowerSeries.substAlgHom (R := ℚ)
          (PowerSeries.HasSubst.of_constantCoeff_zero' hS0)) hHqcube
        simp only [map_pow, map_sub, map_one, PowerSeries.substAlgHom_X,
          PowerSeries.coe_substAlgHom] at h
        linear_combination h - cubic_conservation S C hS hC hS0 hC0
    refine ⟨F, ?_, ?_, ?_⟩
    · intro e
      obtain ⟨k, z, hz⟩ := IsLocalization.Away.surj (3 : ℤ) (coeff e F₀)
      refine ⟨z, k, ?_⟩
      change φ (coeff e F₀) = (z : ℚ) / 3 ^ k
      apply (eq_div_iff (by positivity)).mpr
      have hφ (z : ℤ) : φ (algebraMap ℤ R z) = (z : ℚ) :=
        IsLocalization.Away.lift_eq _ _ z
      have hz' := congrArg φ hz
      rw [map_mul, map_pow, hφ, hφ] at hz'
      exact hz'
    · intro e he
      apply coeff_of_lt_order
      exact lt_of_lt_of_le (by exact_mod_cast he) (hForder.trans (le_order_map φ))
    · have hmapH (i : Fin 2) :
          (H.subst (X i : MvPowerSeries (Fin 2) R)).map φ = Hq.subst (X i) := by
        rw [PowerSeries.map_subst (.X i), map_X]
      have hmap := congrArg (MvPowerSeries.map φ) hF₀
      simp only [map_mul, map_add, map_sub, map_one, map_pow, map_X, hmapH] at hmap
      have hw : HasSubst ![a, b] := hasSubst_of_constantCoeff_zero (by
        intro i
        fin_cases i <;>
          simp [a, b, PowerSeries.constantCoeff_subst_of_constantCoeff_zero, hS0])
      have hcomp (i : Fin 2) :
          (substAlgHom (R := ℚ) hw) (Hq.subst (X i : MvPowerSeries (Fin 2) ℚ)) =
            C.subst (X i : MvPowerSeries (Fin 2) ℚ) := by
        rw [coe_substAlgHom, subst_single Hq _ hw]
        have hwS : (![a, b] : Fin 2 → MvPowerSeries (Fin 2) ℚ) i = S.subst (X i) := by
          fin_cases i <;> rfl
        rw [hwS, ← PowerSeries.subst_comp_subst_apply
          (PowerSeries.HasSubst.of_constantCoeff_zero' hS0) (.X i) Hq, hHC]
      have hfinal := congrArg (substAlgHom (R := ℚ) hw) hmap
      simp only [map_mul, map_add, map_sub, map_one, map_pow, substAlgHom_X,
        hcomp 0, hcomp 1, Matrix.cons_val_zero, Matrix.cons_val_one] at hfinal
      change T = a + b + F.subst ![a, b]
      apply mul_right_cancel₀ hBne
      rw [coe_substAlgHom] at hfinal
      exact hT.trans hfinal.symm

end MetaMathlibExt
