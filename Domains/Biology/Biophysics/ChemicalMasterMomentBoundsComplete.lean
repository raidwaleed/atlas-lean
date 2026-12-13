/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Domains.Biology.Biophysics.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron
import Mathlib.Data.Nat.Choose.Sum

/-!
# Semidefinite-programming bounds on stationary moments of the chemical master equation

The outer SDP approximations of the rational moments of stationary CME solutions
with rational propensities are in
`Domains.Biology.Biophysics.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron`.
This module proves the resulting monotone hierarchy of lower and upper moment bounds
(Kuntz, Thomas, Stan, and Barahona 2019, Corollary 6): for truncation orders
$d_f \le d_1 \le d_2 \le d$, the spectrahedra nest ($E^{d_2} \subseteq E^{d_1}$),
the lower bounds increase monotonically ($L_f^{d_1} \le L_f^{d_2}$), the upper bounds
decrease monotonically ($U_f^{d_2} \le U_f^{d_1}$), and every stationary rational moment
$\langle f / s \rangle_\pi$ lies in $[L_f^{d'}, U_f^{d'}]$ for all $d_f \le d' \le d$.
-/

@[expose] public section

namespace WantedExt.Biology.ChemicalMasterMomentBoundsWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open scoped BigOperators

/-- The SDP lower bound `L^{d'}_f = inf {f^T y : y ∈ E^{d'}}`, in `EReal`. -/
noncomputable def lowerBound {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s : ℕ) (f : MvPolynomial (Fin n) ℝ) (d : ℕ) : EReal :=
  sInf {v : EReal | ∃ y ∈ spectrahedron N b s d_b d_s d,
    v = (dotTrunc (fun β => polyCoeff f β) y d : EReal)}

/-- The SDP upper bound `U^{d'}_f = sup {f^T y : y ∈ E^{d'}}`, in `EReal`. -/
noncomputable def upperBound {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s : ℕ) (f : MvPolynomial (Fin n) ℝ) (d : ℕ) : EReal :=
  sSup {v : EReal | ∃ y ∈ spectrahedron N b s d_b d_s d,
    v = (dotTrunc (fun β => polyCoeff f β) y d : EReal)}

/-- The stationary average `⟨f/s⟩_π = ∑ x, π x * (f x / s x)`. -/
noncomputable def stationaryAvg {n : ℕ} (π : (Fin n → ℕ) → ℝ)
    (f s : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑' x, π x * (polyEval f x / polyEval s x)

section Helpers

private lemma mem_multiIndices_iff {n d : ℕ} (β : Fin n → ℕ) :
    β ∈ multiIndices n d ↔ (∑ i, β i) ≤ d := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (β j))
    (Finset.mem_univ i)).trans h)

private lemma multiIndices_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    multiIndices n d₁ ⊆ multiIndices n d₂ := by
  intro β hβ
  rw [mem_multiIndices_iff] at hβ ⊢
  exact hβ.trans h

private lemma momentMatrixIndices_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    momentMatrixIndices n d₁ ⊆ momentMatrixIndices n d₂ := by
  intro β hβ
  simp only [momentMatrixIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hβ ⊢
  exact ⟨fun i => (hβ.1 i).trans_le (Nat.succ_le_succ h), hβ.2.trans h⟩

private lemma localMatrixIndices_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    localMatrixIndices n d₁ ⊆ localMatrixIndices n d₂ := by
  intro β hβ
  simp only [localMatrixIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hβ ⊢
  exact ⟨fun i => (hβ.1 i).trans_le (Nat.succ_le_succ h), hβ.2.trans h⟩

private lemma polyCoeff_eq_zero_of_totalDegree_lt {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (β : Fin n → ℕ) (hβ : d < ∑ i, β i) :
    polyCoeff p β = 0 := by
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  have he : (∑ i ∈ (Finsupp.equivFunOnFinite.symm β).support,
      (Finsupp.equivFunOnFinite.symm β) i) = ∑ i, β i := by
    change (Finsupp.equivFunOnFinite.symm β).sum (fun _ v => v) = _
    simpa using Finsupp.equivFunOnFinite_symm_sum β
  rw [he]
  exact hp.trans_lt hβ

private lemma dotTrunc_eq_of_totalDegree_le {n d₁ d₂ : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (y : (Fin n → ℕ) → ℝ) (hd : d₁ ≤ d₂) (hp : p.totalDegree ≤ d₁) :
    dotTrunc (fun β => polyCoeff p β) y d₂ = dotTrunc (fun β => polyCoeff p β) y d₁ := by
  unfold dotTrunc
  symm
  refine Finset.sum_subset (multiIndices_mono hd) fun β _ hβ => ?_
  have hgt : d₁ < ∑ i, β i := Nat.lt_of_not_ge fun hle => hβ ((mem_multiIndices_iff β).mpr hle)
  dsimp only
  rw [polyCoeff_eq_zero_of_totalDegree_lt p hp β hgt, zero_mul]

private lemma totalDegree_sum_le {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s'))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_prod_le {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (g : ι → ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ g i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (h a (Finset.mem_insert_self a s'))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_add_C_pow_le {n : ℕ} (a : Fin n) (c : ℝ) (k : ℕ) :
    ((MvPolynomial.X a + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ k).totalDegree ≤ k := by
  calc ((MvPolynomial.X a + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ k).totalDegree
      ≤ k * (MvPolynomial.X a + MvPolynomial.C c : MvPolynomial (Fin n) ℝ).totalDegree :=
        MvPolynomial.totalDegree_pow _ k
    _ ≤ k * 1 := Nat.mul_le_mul_left k <|
        (MvPolynomial.totalDegree_add _ _).trans
          (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_C]))
    _ = k := mul_one k

private lemma totalDegree_add_C_pow_sub_pow_lt {n : ℕ} (a : Fin n) (c : ℝ) (k : ℕ) :
    ((MvPolynomial.X a + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ k -
      (MvPolynomial.X a) ^ k) = 0 ∨
    ((MvPolynomial.X a + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ k -
      (MvPolynomial.X a) ^ k).totalDegree + 1 ≤ k := by
  cases k with
  | zero => left; simp
  | succ m =>
    right
    have hexp : (MvPolynomial.X a + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ (m + 1) -
        (MvPolynomial.X a) ^ (m + 1) =
        ∑ r ∈ Finset.range (m + 1),
          (MvPolynomial.X a) ^ r * (MvPolynomial.C c) ^ (m + 1 - r) *
            ((m + 1).choose r : MvPolynomial (Fin n) ℝ) := by
      rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
    rw [hexp]
    have hdeg : (∑ r ∈ Finset.range (m + 1),
        (MvPolynomial.X a) ^ r * (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ (m + 1 - r) *
          ((m + 1).choose r : MvPolynomial (Fin n) ℝ)).totalDegree ≤ m := by
      refine totalDegree_sum_le (Finset.range (m + 1)) _ m fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : ((MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ r).totalDegree ≤ r := by
        calc ((MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ r).totalDegree
            ≤ r * (MvPolynomial.X a : MvPolynomial (Fin n) ℝ).totalDegree :=
              MvPolynomial.totalDegree_pow _ r
          _ = r := by simp [MvPolynomial.totalDegree_X]
      have h2 : ((MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ (m + 1 - r)).totalDegree = 0 := by
        rw [← map_pow, MvPolynomial.totalDegree_C]
      have h3 : (((m + 1).choose r : ℕ) : MvPolynomial (Fin n) ℝ).totalDegree = 0 := by
        rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C]
      calc ((MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ r *
            (MvPolynomial.C c) ^ (m + 1 - r) *
            ((m + 1).choose r : MvPolynomial (Fin n) ℝ)).totalDegree
          ≤ ((MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ r *
              (MvPolynomial.C c) ^ (m + 1 - r)).totalDegree +
            (((m + 1).choose r : ℕ) : MvPolynomial (Fin n) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ ((MvPolynomial.X a : MvPolynomial (Fin n) ℝ) ^ r).totalDegree +
            ((MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ (m + 1 - r)).totalDegree + 0 := by
            rw [h3]; exact Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) 0
        _ ≤ m := by omega
    omega

private lemma totalDegree_prod_shift_sub_le {n : ℕ} (v : Fin n → ℝ) (α : Fin n → ℕ)
    (s : Finset (Fin n)) :
    ((∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (v i) : MvPolynomial (Fin n) ℝ) ^ α i) -
      ∏ i ∈ s, (MvPolynomial.X i) ^ α i) = 0 ∨
    ((∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (v i) : MvPolynomial (Fin n) ℝ) ^ α i) -
      ∏ i ∈ s, (MvPolynomial.X i) ^ α i).totalDegree + 1 ≤ ∑ i ∈ s, α i := by
  classical
  induction s using Finset.induction with
  | empty => left; simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set A : MvPolynomial (Fin n) ℝ := (MvPolynomial.X a + MvPolynomial.C (v a)) ^ α a
    set B : MvPolynomial (Fin n) ℝ := (MvPolynomial.X a) ^ α a
    set P : MvPolynomial (Fin n) ℝ :=
      ∏ i ∈ s', (MvPolynomial.X i + MvPolynomial.C (v i)) ^ α i
    set Q : MvPolynomial (Fin n) ℝ := ∏ i ∈ s', (MvPolynomial.X i) ^ α i
    have hsplit : A * P - B * Q = (A - B) * P + B * (P - Q) := by ring
    rw [hsplit]
    have hPdeg : P.totalDegree ≤ ∑ i ∈ s', α i :=
      totalDegree_prod_le s' _ α fun i _ => totalDegree_add_C_pow_le i (v i) (α i)
    have hBdeg : B.totalDegree ≤ α a := by
      calc B.totalDegree ≤ α a * (MvPolynomial.X a : MvPolynomial (Fin n) ℝ).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
        _ = α a := by simp [MvPolynomial.totalDegree_X]
    rcases totalDegree_add_C_pow_sub_pow_lt a (v a) (α a) with hAB0 | hABdeg
    · rcases ih with hPQ0 | hPQdeg
      · left; rw [hAB0, hPQ0]; simp
      · right
        rw [hAB0, zero_mul, zero_add]
        have hmul := MvPolynomial.totalDegree_mul B (P - Q)
        omega
    · change (A - B).totalDegree + 1 ≤ α a at hABdeg
      rcases ih with hPQ0 | hPQdeg
      · right
        rw [hPQ0, mul_zero, add_zero]
        have hmul := MvPolynomial.totalDegree_mul (A - B) P
        omega
      · right
        have h1 : ((A - B) * P).totalDegree + 1 ≤ α a + ∑ i ∈ s', α i := by
          have := MvPolynomial.totalDegree_mul (A - B) P; omega
        have h2 : (B * (P - Q)).totalDegree + 1 ≤ α a + ∑ i ∈ s', α i := by
          have := MvPolynomial.totalDegree_mul B (P - Q); omega
        have hadd := MvPolynomial.totalDegree_add ((A - B) * P) (B * (P - Q))
        omega

private lemma gPoly_totalDegree_le {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (d_b d' : ℕ) (α : Fin n → ℕ)
    (hb_deg : ∀ j, (b j).totalDegree ≤ d_b)
    (hα : (∑ i, α i) + d_b ≤ d' + 1) :
    (gPoly N b α).totalDegree ≤ d' := by
  unfold gPoly
  refine totalDegree_sum_le Finset.univ _ d' fun j _ => ?_
  set q : MvPolynomial (Fin n) ℝ :=
    (∏ i, (MvPolynomial.X i + MvPolynomial.C (stoichVec N j i : ℝ)) ^ α i) -
      ∏ i, (MvPolynomial.X i) ^ α i
  rcases totalDegree_prod_shift_sub_le (fun i => (stoichVec N j i : ℝ)) α Finset.univ with
    h0 | hdeg
  · change q = 0 at h0
    rw [h0, mul_zero, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le d'
  · change q.totalDegree + 1 ≤ ∑ i, α i at hdeg
    have hmul := MvPolynomial.totalDegree_mul (b j) q
    have hbj := hb_deg j
    omega

private lemma spectrahedron_anti {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s d₁ d₂ : ℕ)
    (hb_deg : ∀ j, (b j).totalDegree ≤ d_b)
    (hs_deg : s.totalDegree ≤ d_s)
    (hds_d₁ : d_s ≤ d₁) (hd : d₁ ≤ d₂) :
    spectrahedron N b s d_b d_s d₂ ⊆ spectrahedron N b s d_b d_s d₁ := by
  intro y hy
  rcases hy with ⟨hmom, hnorm, hM, hL⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    have hdeg := gPoly_totalDegree_le N b d_b d₁ α hb_deg hα
    rw [← dotTrunc_eq_of_totalDegree_le (gPoly N b α) y hd hdeg]
    exact hmom α (by omega)
  · rw [← dotTrunc_eq_of_totalDegree_le s y hd (hs_deg.trans hds_d₁)]
    exact hnorm
  · let inc : ↥(momentMatrixIndices n d₁) → ↥(momentMatrixIndices n d₂) :=
      fun α => ⟨α.1, momentMatrixIndices_mono hd α.2⟩
    have hsub : momentMatrix y d₁ = (momentMatrix y d₂).submatrix inc inc := rfl
    rw [hsub]
    exact hM.submatrix inc
  · intro i
    let inc : ↥(localMatrixIndices n d₁) → ↥(localMatrixIndices n d₂) :=
      fun α => ⟨α.1, localMatrixIndices_mono hd α.2⟩
    have hsub : localMatrix y d₁ i = (localMatrix y d₂ i).submatrix inc inc := rfl
    rw [hsub]
    exact (hL i).submatrix inc

private lemma polyEval_eq_sum_of_degree {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (x : Fin n → ℕ) :
    polyEval p x = ∑ β ∈ multiIndices n d, polyCoeff p β * monomialEval x β := by
  classical
  let e := Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)
  let t := p.support.map e.toEmbedding
  have ht : t ⊆ multiIndices n d := by
    intro β hβ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hβ
    apply (mem_multiIndices_iff _).mpr
    by_contra h
    have hz := polyCoeff_eq_zero_of_totalDegree_lt p hp (e a) (Nat.lt_of_not_ge h)
    have hn := MvPolynomial.mem_support_iff.mp ha
    exact hn (by simpa [polyCoeff, e] using hz)
  calc
    polyEval p x = ∑ β ∈ t, polyCoeff p β * monomialEval x β := by
      simp [polyEval, MvPolynomial.eval, MvPolynomial.eval₂_eq', t,
        Finset.sum_map, polyCoeff, monomialEval, e]
    _ = ∑ β ∈ multiIndices n d, polyCoeff p β * monomialEval x β := by
      refine Finset.sum_subset ht fun β _ hβ => ?_
      have hz : polyCoeff p β = 0 := by
        by_contra hne
        exact hβ (Finset.mem_map.mpr
          ⟨e.symm β, MvPolynomial.mem_support_iff.mpr hne, e.apply_symm_apply β⟩)
      rw [hz, zero_mul]

private lemma dotTrunc_rationalMomentVec_eq_stationaryAvg {n d' : ℕ}
    (π : (Fin n → ℕ) → ℝ) (f s : MvPolynomial (Fin n) ℝ)
    (hf : f.totalDegree ≤ d')
    (hA : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d' →
      Summable fun x => π x * (monomialEval x β / polyEval s x)) :
    dotTrunc (fun β => polyCoeff f β) (rationalMomentVec π s) d' = stationaryAvg π f s := by
  classical
  have hsum : ∀ β ∈ multiIndices n d',
      Summable fun x => polyCoeff f β * (π x * (monomialEval x β / polyEval s x)) :=
    fun β hβ => (hA β ((mem_multiIndices_iff β).mp hβ)).mul_left _
  unfold dotTrunc rationalMomentVec stationaryAvg
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum]
  refine tsum_congr fun x => ?_
  rw [polyEval_eq_sum_of_degree f hf x, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

end Helpers

/-- **Monotone moment bounds for stationary solutions of the chemical master equation.**
Consider a stochastic reaction network `crn` with `n` species and `m` reactions,
whose propensities `a_j` are nonnegative and vanish unless the reactants of reaction `j` are present
(the fields of `StochasticCRN`), on a state space `S ⊆ ℕ^n` closed under firing a reaction with
nonzero propensity, the operative content of the source's conservative rate matrix. On `S` the
propensities are rational, `a_j = b_j / s`, with polynomials `b_j` of degree at most `d_b` and a
common denominator `s`, positive on `S`, of degree at most `d_s ≤ d`. Let `π` be a stationary
solution (`πQ = 0`, `IsStationarySolution`) with finite rational moments `z_β = ⟨x^β/s⟩` for
`|β| ≤ d + 1` (Assumption 1), and assume the source's degree claim `deg g_α = |α| + d_b - 1`,
in the form that `g_α` has no coefficient beyond degree `d` when `|α| + d_b ≤ d + 1`.
Let `f` be a polynomial of degree at most `d_f`, with `d_s ≤ d_f ≤ d`. With
`L^{d'}_f = inf {f^T y : y ∈ E^{d'}}` and `U^{d'}_f = sup {f^T y : y ∈ E^{d'}}` the semidefinite
programs over the spectrahedra `E^{d'}`, the bounds tighten monotonically around the true moment:
`L^{d_f}_f ≤ L^{d_f+1}_f ≤ ⋯ ≤ L^d_f ≤ ⟨f/s⟩ ≤ U^d_f ≤ ⋯ ≤ U^{d_f}_f` (Corollary 6). The bounds hold
for every stationary solution with these finite moments. The chain starts at `d_f` with
`d_s ≤ d_f`, the source's order convention.

Source: Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4,
https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5, Corollary 6. -/
theorem monotone_moment_bounds {n m : ℕ}
    (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s d : ℕ) (π : (Fin n → ℕ) → ℝ)
    (f : MvPolynomial (Fin n) ℝ) (d_f : ℕ)
    (hS : ∀ j x, x ∈ S → crn.propensity j x ≠ 0 → crn.network.fire j x ∈ S)
    (ha_rat : ∀ j x, x ∈ S → crn.propensity j x = polyEval (b j) x / polyEval s x)
    (hs_pos : ∀ x ∈ S, 0 < polyEval s x)
    (hb_deg : ∀ j, (b j).totalDegree ≤ d_b)
    (hs_deg : s.totalDegree ≤ d_s)
    (hds_d : d_s ≤ d)
    (hstat : IsStationarySolution crn S π)
    (hA1 : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d + 1 →
      Summable fun x => π x * (monomialEval x β / polyEval s x))
    (hg_supp : ∀ α : Fin n → ℕ, (∑ i, α i) + d_b ≤ d + 1 →
      ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff (gPoly crn.network b α) β = 0)
    (hf_deg : f.totalDegree ≤ d_f)
    (hdf_d : d_f ≤ d)
    (hds_df : d_s ≤ d_f) :
    (∀ d₁ d₂ : ℕ, d_f ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ d →
      lowerBound crn.network b s d_b d_s f d₁ ≤ lowerBound crn.network b s d_b d_s f d₂ ∧
      upperBound crn.network b s d_b d_s f d₂ ≤ upperBound crn.network b s d_b d_s f d₁) ∧
    ∀ d' : ℕ, d_f ≤ d' → d' ≤ d →
      lowerBound crn.network b s d_b d_s f d' ≤ (stationaryAvg π f s : EReal) ∧
      (stationaryAvg π f s : EReal) ≤ upperBound crn.network b s d_b d_s f d' := by
  have _ := hdf_d
  have hz_mem_d : rationalMomentVec π s ∈ spectrahedron crn.network b s d_b d_s d :=
    rationalMomentVec_mem_spectrahedron crn S b s d_b d_s d π hS ha_rat hs_pos hb_deg hs_deg
      hds_d hstat hA1 hg_supp
  constructor
  · intro d₁ d₂ hdf_d1 hd12 _hd2d
    have hsub :
        {v : EReal | ∃ y ∈ spectrahedron crn.network b s d_b d_s d₂,
          v = (dotTrunc (fun β => polyCoeff f β) y d₂ : EReal)} ⊆
        {v : EReal | ∃ y ∈ spectrahedron crn.network b s d_b d_s d₁,
          v = (dotTrunc (fun β => polyCoeff f β) y d₁ : EReal)} := by
      rintro v ⟨y, hy, rfl⟩
      refine ⟨y, spectrahedron_anti crn.network b s d_b d_s d₁ d₂ hb_deg hs_deg
        (hds_df.trans hdf_d1) hd12 hy, ?_⟩
      rw [dotTrunc_eq_of_totalDegree_le f y hd12 (hf_deg.trans hdf_d1)]
    exact ⟨sInf_le_sInf hsub, sSup_le_sSup hsub⟩
  · intro d' hdf_d' hd'_d
    have hz_mem : rationalMomentVec π s ∈ spectrahedron crn.network b s d_b d_s d' :=
      spectrahedron_anti crn.network b s d_b d_s d' d hb_deg hs_deg
        (hds_df.trans hdf_d') hd'_d hz_mem_d
    have hval :
        dotTrunc (fun β => polyCoeff f β) (rationalMomentVec π s) d' = stationaryAvg π f s :=
      dotTrunc_rationalMomentVec_eq_stationaryAvg π f s (hf_deg.trans hdf_d')
        fun β hβ => hA1 β (by omega)
    have hmem : (stationaryAvg π f s : EReal) ∈
        {v : EReal | ∃ y ∈ spectrahedron crn.network b s d_b d_s d',
          v = (dotTrunc (fun β => polyCoeff f β) y d' : EReal)} :=
      ⟨rationalMomentVec π s, hz_mem, by rw [hval]⟩
    exact ⟨sInf_le hmem, le_sSup hmem⟩

end WantedExt.Biology.ChemicalMasterMomentBoundsWanted
