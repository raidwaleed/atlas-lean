/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Int.Star
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# Ramanujan's Notebooks, Part I, Chapter 6, Entry 13

Two series in powers of x are summable and equal for |x|>1.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch6

namespace Entry13Ramanujanfactorial

open scoped Nat Real BigOperators Interval Polynomial
open Asymptotics Filter Finset Complex Topology

noncomputable section

private noncomputable def signW (k : ℕ+) : ℝ := (-1 : ℝ) ^ ((k : ℕ) + 1)

private noncomputable def dblL (t : ℝ) (c : ℕ+ × ℕ+) : ℝ :=
  signW c.1 * t ^ ((c.1 : ℕ) * (c.2 : ℕ))

private lemma dblL_summable {t : ℝ} (ht : ‖t‖ < 1) : Summable (dblL t) := by
  apply Summable.of_norm
  have hU := (summable_prod_mul_pow (𝕜 := ℝ) 0 ht).norm
  refine hU.congr (fun c => ?_)
  simp only [dblL, signW]
  have h1 : ‖(((c.2 : ℕ+) : ℕ) : ℝ) ^ (0:ℕ)‖ = 1 := by simp
  have hs : ‖(-1 : ℝ) ^ ((c.1 : ℕ) + 1)‖ = 1 := by simp
  rw [norm_mul, norm_mul, h1, hs, one_mul]

private lemma tsum_pnat_pow (u : ℝ) (hu : ‖u‖ < 1) :
    ∑' m : ℕ+, u ^ ((m : ℕ)) = u / (1 - u) := by
  have hgeo := tsum_geometric_of_norm_lt_one (K := ℝ) (ξ := u) hu
  have h2 : ∑' m : ℕ+, u ^ ((m : ℕ)) = ∑' n : ℕ, u ^ (n + 1) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n => u ^ n)]
  rw [h2]
  simp only [pow_succ']
  rw [tsum_mul_left, hgeo, div_eq_mul_inv]

private lemma inner_eq {t : ℝ} (ht : ‖t‖ < 1) (k : ℕ+) :
    ∑' m : ℕ+, dblL t (k, m) = signW k * (t ^ (k:ℕ) / (1 - t ^ (k:ℕ))) := by
  have hk : (k:ℕ) ≠ 0 := ne_of_gt k.2
  have htk : ‖t ^ (k:ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht hk
  simp only [dblL]
  have hexp : ∀ m : ℕ+, t ^ ((k:ℕ) * (m:ℕ)) = (t ^ (k:ℕ)) ^ ((m:ℕ)) := by
    intro m; rw [pow_mul]
  simp only [hexp]
  rw [tsum_mul_left]
  congr 1
  exact tsum_pnat_pow _ htk

private lemma finite_left (N : ℕ) (t : ℝ) :
    ∑ x ∈ N.divisorsAntidiagonal, ((-1:ℝ)^(x.1+1) * t^(x.1*x.2))
      = (∑ d ∈ N.divisors, (-1:ℝ)^(d+1)) * t^N := by
  have h1 : ∑ x ∈ N.divisorsAntidiagonal, ((-1:ℝ)^(x.1+1) * t^(x.1*x.2))
      = ∑ x ∈ N.divisorsAntidiagonal, ((-1:ℝ)^(x.1+1) * t^N) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hmem := Nat.mem_divisorsAntidiagonal.mp hx
    rw [hmem.1]
  rw [h1, ← Finset.sum_mul]
  congr 1
  have h2 := Nat.sum_divisorsAntidiagonal (M := ℝ) (f := fun a b => (-1:ℝ)^(a+1)) (n := N)
  simpa using h2

/-- Regrouping a summable double series over `ℕ+ × ℕ+` by the product `N = a * b`: if `f` is
summable and `f (a, b) = F (a, b)` for every factorisation `(a, b)` of every `N : ℕ+`, then
`∑' c, f c = ∑' N : ℕ+, ∑ x ∈ (N : ℕ).divisorsAntidiagonal, F x`. -/
private lemma tsum_eq_tsum_divisorsAntidiagonal {f : ℕ+ × ℕ+ → ℝ} (hf : Summable f)
    (F : ℕ × ℕ → ℝ)
    (hF : ∀ (N : ℕ+) (x : ↥((N : ℕ).divisorsAntidiagonal)),
      f (sigmaAntidiagonalEquivProd ⟨N, x⟩) = F x.1) :
    ∑' c : ℕ+ × ℕ+, f c = ∑' N : ℕ+, ∑ x ∈ (N : ℕ).divisorsAntidiagonal, F x := by
  have hsig : Summable (fun c : (N : ℕ+) × ↥((N:ℕ).divisorsAntidiagonal) ↦
      f (sigmaAntidiagonalEquivProd c)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  rw [← sigmaAntidiagonalEquivProd.tsum_eq, Summable.tsum_sigma hsig]
  refine tsum_congr fun N => ?_
  rw [tsum_fintype, ← Finset.sum_attach ((N:ℕ).divisorsAntidiagonal) F]
  exact Finset.sum_congr rfl fun x _ => hF N x

private lemma left_tsum_eq {t : ℝ} (ht : ‖t‖ < 1) :
    ∑' c : ℕ+ × ℕ+, dblL t c
      = ∑' N : ℕ+, (∑ d ∈ (N:ℕ).divisors, (-1:ℝ)^(d+1)) * t^((N:ℕ)) := by
  rw [tsum_eq_tsum_divisorsAntidiagonal (dblL_summable ht)
    (fun p : ℕ × ℕ => (-1:ℝ)^(p.1+1) * t^(p.1*p.2)) (fun _ _ => rfl)]
  exact tsum_congr fun N => finite_left (N:ℕ) t

private lemma left_single_eq {t : ℝ} (ht : ‖t‖ < 1) :
    ∑' k : ℕ+, signW k * (t ^ (k:ℕ) / (1 - t ^ (k:ℕ)))
      = ∑' N : ℕ+, (∑ d ∈ (N:ℕ).divisors, (-1:ℝ)^(d+1)) * t^((N:ℕ)) := by
  have hsum := dblL_summable ht
  have e1 : (∑' k : ℕ+, signW k * (t ^ (k:ℕ) / (1 - t ^ (k:ℕ))))
      = ∑' k : ℕ+, ∑' m : ℕ+, dblL t (k, m) := by
    refine tsum_congr fun k => ?_
    rw [inner_eq ht k]
  rw [e1, ← hsum.tsum_prod]
  exact left_tsum_eq ht

private noncomputable def dblR (t : ℝ) (c : ℕ+ × ℕ+) : ℝ :=
  if (c.2:ℕ) % 2 = (c.1:ℕ) % 2 ∧ (c.1:ℕ) ≤ (c.2:ℕ) then
    if (c.1:ℕ) = (c.2:ℕ) then signW c.1 * t ^ ((c.1:ℕ) * (c.2:ℕ))
    else 2 * signW c.1 * t ^ ((c.1:ℕ) * (c.2:ℕ))
  else 0
private noncomputable def singleR (t : ℝ) (k : ℕ+) : ℝ :=
  signW k * (t ^ ((k:ℕ)^2) * (1 + t ^ (2*(k:ℕ))) / (1 - t ^ (2*(k:ℕ))))
private noncomputable def arithEquiv (k : ℕ+) :
    ℕ ≃ { j : ℕ+ // (j:ℕ) % 2 = (k:ℕ) % 2 ∧ (k:ℕ) ≤ (j:ℕ) } where
  toFun m :=
    let v : ℕ := (k:ℕ) + 2 * m
    have hkpos : 0 < (k:ℕ) := k.2
    have hv : 0 < v := by omega
    have hmod : v % 2 = (k:ℕ) % 2 := by omega
    have hle : (k:ℕ) ≤ v := by omega
    ⟨⟨v, hv⟩, hmod, hle⟩
  invFun j := (((j:ℕ+) : ℕ) - (k:ℕ)) / 2
  left_inv m := by
    have hkpos : 0 < (k:ℕ) := k.2
    simp only
    have : ((k:ℕ) + 2 * m - (k:ℕ)) / 2 = m := by omega
    exact this
  right_inv j := by
    obtain ⟨⟨jv, hjpos⟩, hmod, hle⟩ := j
    simp only [PNat.mk_coe] at hmod hle ⊢
    have hval : (k:ℕ) + 2 * ((jv - (k:ℕ)) / 2) = jv := by omega
    apply Subtype.ext
    apply PNat.eq
    exact hval

private lemma dblR_summable {t : ℝ} (ht : ‖t‖ < 1) : Summable (dblR t) := by
  have hL := dblL_summable ht
  have hLn := hL.norm
  have hmaj : Summable (fun c : ℕ+ × ℕ+ => 2 * ‖dblL t c‖) := hLn.mul_left 2
  apply Summable.of_norm_bounded hmaj
  intro c
  simp only [dblR]
  by_cases hC : (c.2:ℕ) % 2 = (c.1:ℕ) % 2 ∧ (c.1:ℕ) ≤ (c.2:ℕ)
  · rw [ite_eq_left hC]
    by_cases hE : (c.1:ℕ) = (c.2:ℕ)
    · rw [ite_eq_left hE]
      have heq : signW c.1 * t ^ ((c.1:ℕ)*(c.2:ℕ)) = dblL t c := rfl
      rw [heq]
      have hnn := norm_nonneg (dblL t c)
      linarith
    · rw [ite_eq_right hE]
      have hD : ‖dblL t c‖ = ‖t ^ ((c.1:ℕ)*(c.2:ℕ))‖ := by
        simp only [dblL, signW, norm_mul]
        simp
      have h2n : ‖(2:ℝ)‖ = 2 := by
        rw [Real.norm_eq_abs]
        norm_num
      have hsn : ‖signW c.1‖ = 1 := by simp [signW]
      have hR : ‖(2:ℝ) * signW c.1 * t ^ ((c.1:ℕ)*(c.2:ℕ))‖
          = 2 * ‖t ^ ((c.1:ℕ)*(c.2:ℕ))‖ := by
        calc ‖(2:ℝ) * signW c.1 * t ^ ((c.1:ℕ)*(c.2:ℕ))‖
            = ‖(2:ℝ)‖ * ‖signW c.1‖ * ‖t ^ ((c.1:ℕ)*(c.2:ℕ))‖ := by
              rw [norm_mul, norm_mul]
          _ = 2 * ‖t ^ ((c.1:ℕ)*(c.2:ℕ))‖ := by rw [h2n, hsn, mul_one]
      rw [hR, hD]
  · rw [ite_eq_right hC]
    simp only [norm_zero]
    have hnn := norm_nonneg (dblL t c)
    linarith

private lemma dblR_zero (t : ℝ) (k : ℕ+) :
    dblR t (k, ((arithEquiv k) 0).val) = signW k * t ^ ((k:ℕ)^2) := by
  have h0 : (((arithEquiv k) 0).val : ℕ+) = k := by
    simp only [arithEquiv]
    apply PNat.eq
    simp
  rw [h0]
  simp only [dblR]
  simp only [le_refl, and_self]
  simp only [ite_true]
  congr 1
  congr 1
  rw [pow_two]

private lemma dblR_succ (t : ℝ) (k : ℕ+) (m : ℕ) :
    dblR t (k, ((arithEquiv k) (m+1)).val)
      = 2 * signW k * t ^ ((k:ℕ) * ((k:ℕ) + 2 * (m+1))) := by
  have hC1 : ((((arithEquiv k) (m+1)).val : ℕ+) : ℕ) % 2 = (k:ℕ) % 2 := by
    show ((k:ℕ) + 2 * (m+1)) % 2 = (k:ℕ) % 2
    omega
  have hC2 : (k:ℕ) ≤ ((((arithEquiv k) (m+1)).val : ℕ+) : ℕ) := by
    show (k:ℕ) ≤ (k:ℕ) + 2 * (m+1)
    omega
  have hne : (k:ℕ) ≠ ((((arithEquiv k) (m+1)).val : ℕ+) : ℕ) := by
    show (k:ℕ) ≠ (k:ℕ) + 2 * (m+1)
    omega
  have hexp : (k:ℕ) * ((((arithEquiv k) (m+1)).val : ℕ+) : ℕ)
      = (k:ℕ) * ((k:ℕ) + 2 * (m+1)) := by
    show (k:ℕ) * ((k:ℕ) + 2 * (m+1)) = _
    rfl
  simp only [dblR]
  rw [ite_eq_left ⟨hC1, hC2⟩]
  rw [ite_eq_right hne]
  rw [hexp]

private lemma dblR_fiber_support (t : ℝ) (k : ℕ+) :
    Function.support (fun j : ℕ+ => dblR t (k, j))
      ⊆ { j : ℕ+ | (j:ℕ) % 2 = (k:ℕ) % 2 ∧ (k:ℕ) ≤ (j:ℕ) } := by
  intro j hj
  simp only [Function.support, ne_eq] at hj
  show (j:ℕ) % 2 = (k:ℕ) % 2 ∧ (k:ℕ) ≤ (j:ℕ)
  by_contra hcon
  have h0 : dblR t (k, j) = 0 := by
    simp only [dblR]
    rw [ite_eq_right]
    exact hcon
  exact hj h0

private lemma per_k_R {t : ℝ} (ht : ‖t‖ < 1) (k : ℕ+) :
    ∑' j : ℕ+, dblR t (k, j) = singleR t k := by
  have hRsumm := dblR_summable ht
  have e1 : (∑' j : ℕ+, dblR t (k, j))
      = ∑' jm : { j : ℕ+ // (j:ℕ) % 2 = (k:ℕ) % 2 ∧ (k:ℕ) ≤ (j:ℕ) },
          dblR t (k, jm.val) := by
    have hsup := dblR_fiber_support t k
    have h := tsum_subtype_eq_of_support_subset (f := fun j : ℕ+ => dblR t (k, j))
      (s := { j : ℕ+ | (j:ℕ) % 2 = (k:ℕ) % 2 ∧ (k:ℕ) ≤ (j:ℕ) }) hsup
    exact h.symm
  have e2 : (∑' jm : { j : ℕ+ // (j:ℕ) % 2 = (k:ℕ) % 2 ∧ (k:ℕ) ≤ (j:ℕ) },
          dblR t (k, jm.val))
      = ∑' m : ℕ, dblR t (k, ((arithEquiv k) m).val) := by
    have h := (arithEquiv k).tsum_eq (f := fun jm : { j : ℕ+ // _ } => dblR t (k, jm.val))
    exact h.symm
  rw [e1, e2]
  have hfibM : Summable (fun m : ℕ => dblR t (k, ((arithEquiv k) m).val)) := by
    apply hRsumm.comp_injective
    intro a b hab
    have hval : (((arithEquiv k) a).val : ℕ+) = (((arithEquiv k) b).val : ℕ+) :=
      congrArg Prod.snd hab
    have := (arithEquiv k).injective (Subtype.ext hval)
    exact this
  rw [hfibM.tsum_eq_zero_add]
  rw [dblR_zero]
  have htail_eq : ∀ m : ℕ, dblR t (k, ((arithEquiv k) (m+1)).val)
      = (2 * signW k * t ^ ((k:ℕ)^2 + 2*(k:ℕ))) * (t ^ (2*(k:ℕ))) ^ m := by
    intro m
    rw [dblR_succ]
    have hexp : (k:ℕ) * ((k:ℕ) + 2 * (m+1)) = ((k:ℕ)^2 + 2*(k:ℕ)) + m * (2*(k:ℕ)) := by
      ring
    rw [hexp, pow_add, pow_mul]
    ring
  simp only [htail_eq]
  rw [tsum_mul_left]
  have hkpos : 0 < (k:ℕ) := k.2
  have h2k : 2 * (k:ℕ) ≠ 0 := by omega
  have htk2 : ‖t ^ (2*(k:ℕ))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht h2k
  have hgeo := tsum_geometric_of_norm_lt_one (K := ℝ) (ξ := t ^ (2*(k:ℕ))) htk2
  rw [hgeo]
  simp only [singleR]
  have hR_ne : (1:ℝ) - t ^ (2*(k:ℕ)) ≠ 0 := by
    intro h
    have h1 : t ^ (2*(k:ℕ)) = 1 := by linarith
    have hn : ‖t ^ (2*(k:ℕ))‖ = 1 := by rw [h1, norm_one]
    linarith [htk2]
  have hAB : t ^ ((k:ℕ)^2) * t ^ (2*(k:ℕ)) = t ^ ((k:ℕ)^2 + 2*(k:ℕ)) := by
    rw [← pow_add]
  field_simp
  linear_combination (-2 * signW k) * hAB

private noncomputable def wR (p : ℕ × ℕ) : ℝ :=
  if p.2 % 2 = p.1 % 2 ∧ p.1 ≤ p.2 then
    (if p.1 = p.2 then (-1:ℝ)^(p.1+1) else 2 * (-1:ℝ)^(p.1+1))
  else 0
private noncomputable def Rcoeff (N : ℕ) : ℝ := ∑ x ∈ N.divisorsAntidiagonal, wR x

private lemma finite_right (N : ℕ) (t : ℝ) :
    ∑ x ∈ N.divisorsAntidiagonal, (wR x * t^(x.1*x.2))
      = Rcoeff N * t^N := by
  simp only [Rcoeff]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hmem := Nat.mem_divisorsAntidiagonal.mp hx
  rw [hmem.1]

private lemma hgx (t : ℝ) (N : ℕ+) (x : ↥((N : ℕ).divisorsAntidiagonal)) :
    dblR t (sigmaAntidiagonalEquivProd ⟨N, x⟩) = wR x.1 * t^(x.1.1*x.1.2) := by
  simp only [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, dblR, wR, signW,
    Equiv.coe_fn_mk, PNat.mk_coe]
  by_cases hC : x.1.2 % 2 = x.1.1 % 2 ∧ x.1.1 ≤ x.1.2
  · simp only [hC]
    by_cases hE : x.1.1 = x.1.2
    · simp [hE]
    · simp [hE]
  · simp [hC]

private lemma right_tsum_eq {t : ℝ} (ht : ‖t‖ < 1) :
    ∑' c : ℕ+ × ℕ+, dblR t c
      = ∑' N : ℕ+, Rcoeff (N:ℕ) * t^((N:ℕ)) := by
  rw [tsum_eq_tsum_divisorsAntidiagonal (dblR_summable ht)
    (fun p : ℕ × ℕ => wR p * t^(p.1*p.2)) (hgx t)]
  exact tsum_congr fun N => finite_right (N:ℕ) t

private lemma sign_odd (d : ℕ) (hd : Odd d) : (-1:ℝ)^(d+1) = 1 := by
  have h : Even (d+1) := hd.add_odd (by decide)
  exact h.neg_one_pow

private lemma sign_even (d : ℕ) (hd : Even d) : (-1:ℝ)^(d+1) = -1 := by
  have h : Odd (d+1) := hd.add_odd (by decide)
  exact h.neg_one_pow

private lemma sign_add_same (a b : ℕ) (h : a % 2 = b % 2) :
    (-1:ℝ)^(a+1) + (-1:ℝ)^(b+1) = 2 * (-1:ℝ)^(a+1) := by
  have hab : (-1:ℝ)^(b+1) = (-1:ℝ)^(a+1) := by
    rcases Nat.even_or_odd a with ha|ha
    · have hb : Even b := by rw [Nat.even_iff] at ha ⊢; omega
      rw [sign_even a ha, sign_even b hb]
    · have hb : Odd b := by rw [Nat.odd_iff] at ha ⊢; omega
      rw [sign_odd a ha, sign_odd b hb]
  linarith

private lemma sign_add_ne (a b : ℕ) (h : a % 2 ≠ b % 2) :
    (-1:ℝ)^(a+1) + (-1:ℝ)^(b+1) = 0 := by
  rcases Nat.even_or_odd a with ha|ha
  · have hb : Odd b := by
      by_contra hcon
      have he : Even b := Nat.not_odd_iff_even.mp hcon
      rw [Nat.even_iff] at ha he
      exact h (by omega)
    rw [sign_even a ha, sign_odd b hb]; norm_num
  · have hb : Even b := by
      by_contra hcon
      have ho : Odd b := Nat.not_even_iff_odd.mp hcon
      rw [Nat.odd_iff] at ha ho
      exact h (by omega)
    rw [sign_odd a ha, sign_even b hb]; norm_num

private noncomputable def Rdiff2 (x : ℕ × ℕ) : ℝ := wR x - (-1:ℝ)^(x.1+1)

private lemma Rdiff_pair2 (a b : ℕ) : Rdiff2 (a, b) + Rdiff2 (b, a) = 0 := by
  simp only [Rdiff2, wR]
  by_cases hab : a = b
  · subst hab
    simp
  · have hlt : a < b ∨ b < a := by omega
    rcases hlt with h|h
    · have hab_le : a ≤ b := le_of_lt h
      have hba_nle : ¬ (b ≤ a) := by omega
      by_cases hpar : b % 2 = a % 2
      · have hpar2 : a % 2 = b % 2 := hpar.symm
        have hs := sign_add_same a b hpar2
        simp [hab, hpar, hab_le, hba_nle]
        linarith
      · have hpar2 : a % 2 ≠ b % 2 := by omega
        have hs := sign_add_ne a b hpar2
        simp [hab, hpar, hab_le, hba_nle]
        linarith
    · have hba_le : b ≤ a := le_of_lt h
      have hab_nle : ¬ (a ≤ b) := by omega
      by_cases hpar : a % 2 = b % 2
      · have hs := sign_add_same b a hpar.symm
        simp [hab, hpar, hba_le, hab_nle, Ne.symm hab]
        linarith
      · have hpar2 : b % 2 ≠ a % 2 := by omega
        have hs := sign_add_ne b a hpar2
        simp [hab, hpar, hba_le, hab_nle]
        linarith

private lemma R_eq_coeff2 (N : ℕ) :
    Rcoeff N = ∑ d ∈ N.divisors, (-1:ℝ)^(d+1) := by
  have hCoeff : (∑ d ∈ N.divisors, (-1:ℝ)^(d+1))
      = ∑ x ∈ N.divisorsAntidiagonal, (-1:ℝ)^(x.1+1) := by
    have h2 := Nat.sum_divisorsAntidiagonal (M := ℝ) (f := fun a b => (-1:ℝ)^(a+1)) (n := N)
    simpa using h2.symm
  rw [hCoeff]
  simp only [Rcoeff]
  have hsub : ∑ x ∈ N.divisorsAntidiagonal, Rdiff2 x = 0 := by
    apply Finset.sum_involution (fun a ha => (a.2, a.1))
    · intro a ha
      exact Rdiff_pair2 a.1 a.2
    · rintro ⟨a1, a2⟩ ha hne
      intro hcon
      apply hne
      have h1 : (a2, a1) = (a1, a2) := hcon
      have h2 : a2 = a1 := congrArg Prod.fst h1
      have h3 : a1 = a2 := congrArg Prod.snd h1
      rw [h3] at hne
      simp only [Rdiff2, wR] at hne
      simp at hne
    · intro a ha
      have hmem := Nat.mem_divisorsAntidiagonal.mp ha
      rw [Nat.mem_divisorsAntidiagonal]
      constructor
      · rw [mul_comm]; exact hmem.1
      · exact hmem.2
    · intro a ha
      simp
  have hsplit := Finset.sum_sub_distrib (s := N.divisorsAntidiagonal)
    (f := fun x : ℕ × ℕ => wR x)
    (g := fun x : ℕ × ℕ => (-1:ℝ)^(x.1+1))
  have hRdiff_eq : ∀ x : ℕ × ℕ, Rdiff2 x = wR x - (-1:ℝ)^(x.1+1) := fun x => rfl
  simp only [hRdiff_eq] at hsub
  rw [hsplit] at hsub
  linarith

private lemma right_single_eq2 {t : ℝ} (ht : ‖t‖ < 1) :
    ∑' k : ℕ+, singleR t k
      = ∑' N : ℕ+, Rcoeff (N:ℕ) * t^((N:ℕ)) := by
  have hsum := dblR_summable ht
  have e1 : (∑' k : ℕ+, singleR t k)
      = ∑' k : ℕ+, ∑' j : ℕ+, dblR t (k, j) := by
    refine tsum_congr fun k => ?_
    rw [per_k_R ht k]
  rw [e1, ← hsum.tsum_prod]
  exact right_tsum_eq ht

private lemma t_main_eq2 {t : ℝ} (ht : ‖t‖ < 1) :
    (∑' k : ℕ+, signW k * (t ^ (k:ℕ) / (1 - t ^ (k:ℕ))))
      = ∑' k : ℕ+, singleR t k := by
  rw [left_single_eq ht, right_single_eq2 ht]
  refine tsum_congr fun N => ?_
  have hN : (N:ℕ) ≠ 0 := ne_of_gt N.2
  rw [R_eq_coeff2 (N:ℕ)]

/-- **Ramanujan's transformation of the alternating series of 1/(x^k - 1).** For every real number
$x$ with $|x| > 1$, we have $x^k - 1 \ne 0$ and $x^{k^2}(x^{2k} - 1) \ne 0$ for every integer
$k \ge 1$, the series $\sum_{k \ge 1} (-1)^{k+1}/(x^k - 1)$ and
$\sum_{k \ge 1} (-1)^{k+1}(x^{2k} + 1)/(x^{k^2}(x^{2k} - 1))$ are summable, and
$\sum_{k=1}^{\infty} (-1)^{k+1}/(x^k - 1) =
\sum_{k=1}^{\infty} (-1)^{k+1}(x^{2k} + 1)/(x^{k^2}(x^{2k} - 1))$.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 6.
Proves `Wanted` entry `ramanujan_part1_ch6_entry13_ramanujanfactorial`.
-/
theorem ramanujan_part1_ch6_entry13_ramanujanfactorial (x : ℝ) (hx : 1 < |x|) :
    let leftTerm := fun j : ℕ =>
      (-1 : ℝ) ^ (j + 2) / (x ^ (j + 1) - 1)
    let rightTerm := fun j : ℕ =>
      ((-1 : ℝ) ^ (j + 2) * (x ^ (2 * (j + 1)) + 1)) /
        (x ^ ((j + 1) ^ 2) * (x ^ (2 * (j + 1)) - 1))
    (∀ j : ℕ, x ^ (j + 1) - 1 ≠ 0) ∧
      (∀ j : ℕ,
        x ^ ((j + 1) ^ 2) * (x ^ (2 * (j + 1)) - 1) ≠ 0) ∧
      Summable leftTerm ∧ Summable rightTerm ∧
      ∑' j, leftTerm j = ∑' j, rightTerm j := by
  intro leftTerm rightTerm
  have hx0 := abs_pos.mp (zero_lt_one.trans hx)
  set t : ℝ := x⁻¹ with ht_def
  have hx_norm : (1:ℝ) < ‖x‖ := by rw [Real.norm_eq_abs]; exact hx
  have ht_norm : ‖t‖ < 1 := by
    rw [ht_def, norm_inv]
    exact inv_lt_one_of_one_lt₀ hx_norm
  have hx_pow_ne_one : ∀ n : ℕ, n ≠ 0 → x ^ n ≠ 1 := by
    intro n hn h
    have habs : |x ^ n| = 1 := by rw [h, abs_one]
    exact hx.ne' ((abs_pow_eq_one x hn).mp habs)
  have hleft_ne : ∀ j : ℕ, x ^ (j + 1) - 1 ≠ 0 := fun j =>
    sub_ne_zero.mpr (hx_pow_ne_one (j + 1) (by omega))
  have hright_ne : ∀ j : ℕ,
      x ^ ((j + 1) ^ 2) * (x ^ (2 * (j + 1)) - 1) ≠ 0 := fun j =>
    mul_ne_zero (pow_ne_zero _ hx0) (sub_ne_zero.mpr (hx_pow_ne_one (2 * (j + 1)) (by omega)))
  have hx_pow_ne : ∀ n : ℕ, x ^ n ≠ 0 := fun n => pow_ne_zero n hx0
  have hleft_eq : ∀ j : ℕ, leftTerm j
      = (-1:ℝ)^(j+2) * (t^(j+1) / (1 - t^(j+1))) := by
    intro j
    unfold leftTerm
    have htp : t^(j+1) = (x^(j+1))⁻¹ := by rw [ht_def, inv_pow]
    rw [htp]
    have hxj : x^(j+1) ≠ 0 := hx_pow_ne _
    have h1 : (1:ℝ) - (x^(j+1))⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (inv_ne_one.mpr (hx_pow_ne_one (j + 1) (by omega))).symm
    field_simp
  have hright_eq : ∀ j : ℕ, rightTerm j
      = (-1:ℝ)^(j+2) * (t^((j+1)^2) * (1 + t^(2*(j+1))) / (1 - t^(2*(j+1)))) := by
    intro j
    unfold rightTerm
    have htp1 : t^((j+1)^2) = (x^((j+1)^2))⁻¹ := by rw [ht_def, inv_pow]
    have htp2 : t^(2*(j+1)) = (x^(2*(j+1)))⁻¹ := by rw [ht_def, inv_pow]
    rw [htp1, htp2]
    have hx1 : x^((j+1)^2) ≠ 0 := hx_pow_ne _
    have hx2 : x^(2*(j+1)) ≠ 0 := hx_pow_ne _
    have h1 : (1:ℝ) - (x^(2*(j+1)))⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (inv_ne_one.mpr (hx_pow_ne_one (2 * (j + 1)) (by omega))).symm
    field_simp
  -- Both single series are row sums of the summable double series above.
  let L := fun k : ℕ+ => signW k * (t ^ (k : ℕ) / (1 - t ^ (k : ℕ)))
  have hL : Summable L := (dblL_summable ht_norm).prod.congr (inner_eq ht_norm)
  have hR : Summable (singleR t) := (dblR_summable ht_norm).prod.congr (per_k_R ht_norm)
  let e := Equiv.pnatEquivNat.symm
  have hl : leftTerm = L ∘ e := funext hleft_eq
  have hr : rightTerm = singleR t ∘ e := funext hright_eq
  rw [hl, hr]
  refine ⟨hleft_ne, hright_ne, hL.comp_injective e.injective, hR.comp_injective e.injective, ?_⟩
  exact (e.tsum_eq L).trans ((t_main_eq2 ht_norm).trans (e.tsum_eq (singleR t)).symm)

end

end Entry13Ramanujanfactorial

end MathlibExt.Analysis.Ramanujan.Part1Ch6
