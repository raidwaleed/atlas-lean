/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Domains.Biology.Dynamics.TuringPatterns
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # Principal-minor signs exclude Turing bifurcations

For an `n`-component reaction-diffusion system `∂ₜ u = D ∇² u + f(u)` with diagonal diffusion
matrix `D = diag(d₁, …, dₙ)`, `dᵢ ≥ 0`, linearized at a homogeneous equilibrium with Jacobian `J`,
the Fourier mode with `|k|² = μ > 0` evolves under `J - μ D`. This file states that sign
conditions on the principal minors of `J` keep `det (J - μ D)` away from zero, so no Turing
(zero-eigenvalue) neutral mode exists for any choice of diffusion rates, and any growing mode is
preceded by a wave (purely imaginary, nonzero) neutral mode. The two-species case of
diffusion-driven instability is `MathlibExt.Biology.Dynamics.TuringPatterns.turing_instability`.
-/

@[expose] public section

open Matrix

namespace WantedExt.Biology.PrincipalMinorTuringWanted

private lemma det_add_diagonal_ge :
    ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      (∀ i, 0 ≤ v i) →
      (∀ k : ℕ, k ≤ n → ∀ w : Fin k → Fin n, StrictMono w →
        0 ≤ (B.submatrix w w).det) →
      B.det ≤ (B + diagonal v).det
  | 0, B, v, _, _ => by
    simp
  | n + 1, B, v, hv, hB => by
    classical
    have hstep : ∀ T : Finset (Fin (n + 1)),
        B.det ≤ (B + diagonal (fun i => if i ∈ T then v i else 0)).det := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have hzero : diagonal (fun i : Fin (n + 1) => if i ∈ (∅ : Finset (Fin (n + 1)))
            then v i else 0) = 0 := by
          ext i j
          simp [diagonal]
        rw [hzero, add_zero]
      | @insert a S ha ih =>
        let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          B + diagonal (fun i => if i ∈ S then v i else 0)
        have hupd : B + diagonal (fun i => if i ∈ insert a S then v i else 0) =
            M.updateRow a (M a + v a • Pi.single a (1 : ℝ)) := by
          ext i j
          by_cases hia : i = a
          · subst hia
            by_cases hj : j = i
            · subst hj
              simp [M, diagonal, ha]
            · simp [M, diagonal, hj, Ne.symm hj]
          · simp [M, diagonal, hia]
        rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
        have hsingle : (M.updateRow a (Pi.single a (1 : ℝ))).det =
            (M.submatrix a.succAbove a.succAbove).det := by
          rw [Matrix.det_succ_row _ a]
          rw [Finset.sum_eq_single a]
          · simp [Matrix.updateRow_self, Pi.single_eq_same, ← two_mul, pow_mul]
          · intro j _ hja
            simp [Matrix.updateRow_self, Pi.single_eq_of_ne hja]
          · intro hmem
            exact (hmem (Finset.mem_univ a)).elim
        rw [hsingle]
        have hsub_eq : M.submatrix a.succAbove a.succAbove =
            B.submatrix a.succAbove a.succAbove +
              diagonal (fun j : Fin n => if a.succAbove j ∈ S then v (a.succAbove j) else 0) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [M, diagonal]
          · have hne : a.succAbove i ≠ a.succAbove j := fun h => hij (a.succAbove_right_injective h)
            simp [M, diagonal, hij, hne]
        have hminor_sub : ∀ k : ℕ, k ≤ n → ∀ w : Fin k → Fin n, StrictMono w →
            0 ≤ ((B.submatrix a.succAbove a.succAbove).submatrix w w).det := by
          intro k hk w hw
          have heq : (B.submatrix a.succAbove a.succAbove).submatrix w w =
              B.submatrix (a.succAbove ∘ w) (a.succAbove ∘ w) := rfl
          rw [heq]
          exact hB k (hk.trans (Nat.le_succ n)) (a.succAbove ∘ w)
            ((Fin.strictMono_succAbove a).comp hw)
        have hsub_ge : (B.submatrix a.succAbove a.succAbove).det ≤
            (M.submatrix a.succAbove a.succAbove).det := by
          rw [hsub_eq]
          exact det_add_diagonal_ge (B.submatrix a.succAbove a.succAbove)
            (fun j => if a.succAbove j ∈ S then v (a.succAbove j) else 0)
            (fun j => by split_ifs <;> [exact hv _; exact le_rfl])
            hminor_sub
        have hsub_nonneg : 0 ≤ (M.submatrix a.succAbove a.succAbove).det :=
          (hB n (Nat.le_succ n) a.succAbove (Fin.strictMono_succAbove a)).trans hsub_ge
        have hterm : 0 ≤ v a * (M.submatrix a.succAbove a.succAbove).det :=
          mul_nonneg (hv a) hsub_nonneg
        linarith
    have huniv : diagonal (fun i : Fin (n + 1) => if i ∈ (Finset.univ : Finset (Fin (n + 1)))
        then v i else 0) = diagonal v := by
      ext i j
      simp [diagonal]
    simpa only [huniv] using hstep Finset.univ

private lemma mem_spectrum_iff_isRoot_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ A.charpoly.IsRoot z := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Polynomial.IsRoot.def]
  have hdet : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A).det = A.charpoly.eval z := by
    rw [Matrix.eval_charpoly]
    rfl
  rw [hdet]

private lemma mem_spectrum_iff_det_sub_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hsmul : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  rw [hsmul]

private lemma mem_spectrum_conj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) :
    starRingEnd ℂ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_det_sub_eq_zero] at hz ⊢
  have hmap : ((starRingEnd ℂ z) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      M.map (algebraMap ℝ ℂ)) =
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero]

private lemma neg_one_pow_mul_det_pos_of_isHurwitz {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsHurwitz) :
    0 < (-1) ^ n * J.det := by
  have hno_root : ∀ t : ℝ, 0 ≤ t → J.charpoly.eval t ≠ 0 := by
    intro t ht heval
    have hC : (J.map (algebraMap ℝ ℂ)).charpoly.IsRoot (t : ℂ) := by
      rw [Polynomial.IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map]
      change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ t) J.charpoly = 0
      rw [Polynomial.eval₂_at_apply, heval, map_zero]
    have hspec : (t : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) :=
      (mem_spectrum_iff_isRoot_charpoly _ _).mpr hC
    have hlt := hJ (t : ℂ) hspec
    simp only [Complex.ofReal_re] at hlt
    linarith
  have hmonic : J.charpoly.Monic := Matrix.charpoly_monic J
  have hdeg : J.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hpos_large : ∃ T : ℝ, 0 ≤ T ∧ 0 < J.charpoly.eval T := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, le_rfl, ?_⟩
      simp
    · have htend : Filter.Tendsto (fun t : ℝ => J.charpoly.eval t) Filter.atTop Filter.atTop :=
        Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
          (by rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]; exact_mod_cast hn)
          (by rw [hmonic.leadingCoeff]; norm_num)
      have hev := (Filter.tendsto_atTop.mp htend 1).and (Filter.eventually_ge_atTop (0 : ℝ))
      obtain ⟨T, hT1, hT0⟩ := hev.exists
      exact ⟨T, hT0, by linarith⟩
  obtain ⟨T, hT0, hTpos⟩ := hpos_large
  have heval0_ne : J.charpoly.eval 0 ≠ 0 := hno_root 0 le_rfl
  have heval0_pos : 0 < J.charpoly.eval 0 := by
    by_contra hle
    push Not at hle
    have hlt : J.charpoly.eval 0 < 0 := lt_of_le_of_ne hle heval0_ne
    have h0mem : (0 : ℝ) ∈ Set.Icc (J.charpoly.eval 0) (J.charpoly.eval T) :=
      ⟨hlt.le, hTpos.le⟩
    obtain ⟨c, hc, hceval⟩ := intermediate_value_Icc hT0 J.charpoly.continuous.continuousOn h0mem
    exact hno_root c hc.1 hceval
  have heval0_eq : J.charpoly.eval 0 = (-1) ^ n * J.det := by
    rw [Matrix.eval_charpoly]
    have h0 : Matrix.scalar (Fin n) (0 : ℝ) - J = -J := by
      ext i j
      simp
    rw [h0, Matrix.det_neg, Fintype.card_fin]
  linarith

private lemma exists_roots_tuple {n : ℕ} {p : Polynomial ℂ} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    ∃ r : Fin n → ℂ,
      (∀ z : ℂ, p.eval z = ∏ i : Fin n, (z - r i)) ∧
      (∀ i : Fin n, p.IsRoot (r i)) := by
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = n := by
    rw [← hdeg]
    exact hsplits.natDegree_eq_card_roots.symm
  let L : List ℂ := p.roots.toList
  have hLlen : L.length = n := by
    rw [Multiset.length_toList, hcard]
  let r : Fin n → ℂ := fun i => L[i.val]'(by omega)
  have hprod : p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
    have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
      (by rw [hcard, hdeg])
    rw [← hfac]
    have hlist : p.roots = (L : Multiset ℂ) := (Multiset.coe_toList p.roots).symm
    rw [hlist, Multiset.map_coe, Multiset.prod_coe]
    have hfin : (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) =
        (L.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [hLlen]
      · intro i hi1 hi2
        simp [r]
    exact hfin.symm
  refine ⟨r, fun z => ?_, fun i => ?_⟩
  · conv_lhs => rw [hprod]
    simp [Polynomial.eval_prod]
  · rw [Polynomial.IsRoot.def, hprod]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- **Principal-minor signs exclude Turing bifurcation** (Villar-Sepúlveda–Champneys 2023,
Theorem 1). Let `J` be a real `n × n` matrix that is stable without diffusion (`J.IsHurwitz`:
every complex eigenvalue has negative real part), and suppose `(-1)ᵏ M_{i₁ ⋯ iₖ} ≥ 0` for every
`k = 1, …, n - 1` and every increasing word `i₁ < ⋯ < iₖ`, where `M_{i₁ ⋯ iₖ}` is the principal
minor of `J` on rows and columns `i₁, …, iₖ` (the determinant of `J.submatrix w w` for the
strictly increasing `w : Fin k → Fin n`). Fix a diagonal diffusion matrix `D = diagonal d` with
`d ≥ 0` and let `μ > 0`. Then

* `(-1)ⁿ det (J - μ D) > 0`;
* hence `0` is not an eigenvalue of `J - μ D` (no Turing neutral mode), so for no choice of
  diffusion rates does a real eigenvalue reach or cross `0`: there is no Turing bifurcation;
* any growing mode can only arise after a wave neutral mode: if `J - μ D` has an eigenvalue with
  positive real part, then for the same `J` and `D` there are `ν` with `0 < ν < μ` and a real
  `ω ≠ 0` such that `± i ω` are eigenvalues of `J - ν D`.

Nothing further is claimed about wave neutral modes or wave instabilities.

The stability hypothesis enters through `(-1)ⁿ det J > 0`, the term of the principal-minor
expansion of `(-1)ⁿ det (J - μ D)` with no diffusion factor; the remaining terms are
nonnegative by the sign conditions. The last claim follows since the eigenvalues of `J - ν D`
depend continuously on `ν`, lie in the open left half-plane at `ν = 0`, and never equal `0`.

Sources: E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39,
https://doi.org/10.1007/s00285-023-01870-3, Section 2, Definition 1 and Theorem 1. -/
public theorem neg_one_pow_mul_det_sub_smul_diagonal_pos {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsHurwitz)
    (hminor : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∀ w : Fin k → Fin n, StrictMono w →
      0 ≤ (-1) ^ k * (J.submatrix w w).det)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (μ : ℝ) (hμ : 0 < μ) :
    0 < (-1) ^ n * (J - μ • diagonal d).det ∧
      (0 : ℂ) ∉ spectrum ℂ ((J - μ • diagonal d).map (algebraMap ℝ ℂ)) ∧
      ((∃ z ∈ spectrum ℂ ((J - μ • diagonal d).map (algebraMap ℝ ℂ)), 0 < z.re) →
        ∃ ν : ℝ, 0 < ν ∧ ν < μ ∧ ∃ ω : ℝ, ω ≠ 0 ∧
          (ω : ℂ) * Complex.I ∈ spectrum ℂ ((J - ν • diagonal d).map (algebraMap ℝ ℂ)) ∧
          -((ω : ℂ) * Complex.I) ∈ spectrum ℂ ((J - ν • diagonal d).map (algebraMap ℝ ℂ))) := by
  -- Helper: Part 1 and Part 2 for ANY `ν ≥ 0`.
  have hdet_pos : ∀ ν : ℝ, 0 ≤ ν → 0 < (-1) ^ n * (J - ν • diagonal d).det := by
    intro ν hν
    have hJdet : 0 < (-1) ^ n * J.det := neg_one_pow_mul_det_pos_of_isHurwitz J hJ
    have hneg_eq : (-1) ^ n * (J - ν • diagonal d).det =
        (-J + diagonal (fun i => ν * d i)).det := by
      have h1 : (-1 : ℝ) ^ n * (J - ν • diagonal d).det = (-(J - ν • diagonal d)).det := by
        rw [Matrix.det_neg, Fintype.card_fin]
      rw [h1]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp [diagonal]; ring
      · simp [hij, diagonal]
    have hJneg : (-J).det = (-1) ^ n * J.det := by
      rw [Matrix.det_neg, Fintype.card_fin]
    have hmin_neg : ∀ k : ℕ, k ≤ n → ∀ w : Fin k → Fin n, StrictMono w →
        0 ≤ ((-J).submatrix w w).det := by
      intro k hk w hw
      have hsub : ((-J).submatrix w w).det = (-1) ^ k * (J.submatrix w w).det := by
        have : (-J).submatrix w w = -(J.submatrix w w) := by ext i j; simp
        rw [this, Matrix.det_neg, Fintype.card_fin]
      rw [hsub]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · rcases eq_or_lt_of_le hk with rfl | hkn
        · have hw_id : w = id := by
            funext i
            have h1 : ∀ j : Fin k, j.val ≤ (w j).val := fun j => hw.id_le j
            have h2 : ∀ j : Fin k, (w j).val ≤ j.val := by
              intro j
              by_contra hlt
              push Not at hlt
              have hcard : k - j.val ≤ k - (w j).val := by
                have hinj := hw.injective
                have hsub_fin : (Finset.univ.filter (fun m : Fin k => j ≤ m)).card ≤
                    (Finset.univ.filter (fun m : Fin k => w j ≤ m)).card := by
                  refine Finset.card_le_card_of_injOn w ?_ (hinj.injOn)
                  intro m hm
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
                  exact hw.monotone hm
                have hc1 : (Finset.univ.filter (fun m : Fin k => j ≤ m)).card = k - j.val := by
                  have : Finset.univ.filter (fun m : Fin k => j ≤ m) =
                      Finset.Ici j := by ext m; simp
                  rw [this, Fin.card_Ici]
                have hc2 : (Finset.univ.filter (fun m : Fin k => w j ≤ m)).card =
                    k - (w j).val := by
                  have : Finset.univ.filter (fun m : Fin k => w j ≤ m) =
                      Finset.Ici (w j) := by ext m; simp
                  rw [this, Fin.card_Ici]
                omega
              omega
            exact Fin.ext (le_antisymm (h2 i) (h1 i))
          subst hw_id
          have : J.submatrix id id = J := rfl
          rw [this]
          exact hJdet.le
        · exact hminor k hk1 (Nat.le_sub_one_of_lt hkn) w hw
    rw [hneg_eq]
    have hge := det_add_diagonal_ge (-J) (fun i => ν * d i)
      (fun i => mul_nonneg hν (hd i)) hmin_neg
    linarith
  have hzero_not_spec : ∀ ν : ℝ, 0 ≤ ν →
      (0 : ℂ) ∉ spectrum ℂ ((J - ν • diagonal d).map (algebraMap ℝ ℂ)) := by
    intro ν hν hmem
    rw [mem_spectrum_iff_det_sub_eq_zero, zero_smul, zero_sub, Matrix.det_neg,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hmem
    have hpos := hdet_pos ν hν
    have hne : (J - ν • diagonal d).det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hCne : (-1 : ℂ) ^ Fintype.card (Fin n) *
        (algebraMap ℝ ℂ ((J - ν • diagonal d).det)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by simpa using hne)
    exact hCne hmem
  refine ⟨hdet_pos μ hμ.le, hzero_not_spec μ hμ.le, ?_⟩
  -- Part 3: Wave neutral mode via compactness of roots and `sInf`.
  intro ⟨zμ, hzμ_spec, hzμ_pos⟩
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun ν => (J - ν • diagonal d).map (algebraMap ℝ ℂ)
  let P : ℝ → ℂ → ℂ := fun ν z => (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M ν).det
  have hP_cont : Continuous (fun p : ℝ × ℂ => P p.1 p.2) := by
    have hP_eq : ∀ p : ℝ × ℂ, P p.1 p.2 =
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin n,
              ((if σ i = i then p.2 else 0) -
                ((J (σ i) i : ℂ) - (p.1 : ℂ) * (if σ i = i then (d i : ℂ) else 0))) := by
      intro p
      simp only [P, M, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : σ i = i <;> simp [h]
    simp_rw [hP_eq]
    have hsum_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ × ℂ → ℂ),
        (∀ a ∈ s, Continuous (f a)) → Continuous (fun p => ∑ a ∈ s, f a p) := by
      intro ι s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hprod_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ × ℂ → ℂ),
        (∀ a ∈ s, Continuous (f a)) → Continuous (fun p => ∏ a ∈ s, f a p) := by
      intro ι s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).mul
          (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine hsum_cont (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun σ p =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin n,
          ((if σ i = i then p.2 else 0) -
            ((J (σ i) i : ℂ) - (p.1 : ℂ) * (if σ i = i then (d i : ℂ) else 0)))) fun σ _ => ?_
    refine continuous_const.mul (hprod_cont (Finset.univ : Finset (Fin n)) (fun i p =>
      (if σ i = i then p.2 else 0) -
        ((J (σ i) i : ℂ) - (p.1 : ℂ) * (if σ i = i then (d i : ℂ) else 0))) fun i _ => ?_)
    by_cases h : σ i = i <;> simp [h] <;> fun_prop
  have hP_eval : ∀ ν z, P ν z = (M ν).charpoly.eval z := by
    intro ν z
    change (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M ν).det = (M ν).charpoly.eval z
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  -- Uniform bound `R` on all eigenvalues of `M ν` for `ν ∈ Icc 0 μ` via max-entry norm.
  let R : ℝ := ∑ i : Fin n, ∑ j : Fin n, (|J i j| + μ * |d i|)
  have hR : ∀ ν ∈ Set.Icc (0 : ℝ) μ, ∀ z ∈ spectrum ℂ (M ν), ‖z‖ ≤ R := by
    intro ν hν z hz
    rw [mem_spectrum_iff_det_sub_eq_zero] at hz
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hne_exists : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
      (by obtain ⟨i, _⟩ := hne_exists; exact ⟨i, Finset.mem_univ i⟩)
    have hvi₀_pos : 0 < ‖v i₀‖ := by
      obtain ⟨i, hi⟩ := hne_exists
      exact lt_of_lt_of_le (norm_pos_iff.mpr hi) (hi₀ i (Finset.mem_univ i))
    have hrow : z * v i₀ = ∑ j : Fin n, M ν i₀ j * v j := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv_eq
      have h0 := congr_fun hv_eq i₀
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct] at h0
      exact sub_eq_zero.mp h0
    have hnorm : ‖z‖ * ‖v i₀‖ ≤ (∑ j : Fin n, ‖M ν i₀ j‖) * ‖v i₀‖ := by
      calc
        ‖z‖ * ‖v i₀‖ = ‖z * v i₀‖ := (norm_mul z (v i₀)).symm
        _ = ‖∑ j : Fin n, M ν i₀ j * v j‖ := by rw [hrow]
        _ ≤ ∑ j : Fin n, ‖M ν i₀ j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, ‖M ν i₀ j‖ * ‖v i₀‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
        _ = (∑ j : Fin n, ‖M ν i₀ j‖) * ‖v i₀‖ := by rw [Finset.sum_mul]
    have hle_row : ‖z‖ ≤ ∑ j : Fin n, ‖M ν i₀ j‖ := le_of_mul_le_mul_right hnorm hvi₀_pos
    have hrow_le : ∑ j : Fin n, ‖M ν i₀ j‖ ≤ ∑ j : Fin n, (|J i₀ j| + μ * |d i₀|) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hMij : M ν i₀ j = ((J i₀ j - ν * (if i₀ = j then d i₀ else 0) : ℝ) : ℂ) := by
        by_cases hij : i₀ = j <;> simp [M, hij, diagonal]
      rw [hMij, Complex.norm_real, Real.norm_eq_abs]
      by_cases hij : i₀ = j
      · subst hij
        simp only [↓reduceIte]
        calc
          |J i₀ i₀ - ν * d i₀| ≤ |J i₀ i₀| + |ν * d i₀| := abs_sub _ _
          _ = |J i₀ i₀| + |ν| * |d i₀| := by rw [abs_mul]
          _ = |J i₀ i₀| + ν * |d i₀| := by rw [abs_of_nonneg hν.1]
          _ ≤ |J i₀ i₀| + μ * |d i₀| := by nlinarith [hν.2, abs_nonneg (d i₀)]
      · simp only [hij, ↓reduceIte, mul_zero, sub_zero]
        nlinarith [hμ.le, abs_nonneg (d i₀)]
    have hle_all : ∑ j : Fin n, (|J i₀ j| + μ * |d i₀|) ≤ R :=
      Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, (|J i j| + μ * |d i|))
        (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i₀)
    exact hle_row.trans (hrow_le.trans hle_all)
  -- Define `K = {ν ∈ [0, μ] | ∃ z ∈ spectrum ℂ (M ν), 0 ≤ z.re}`.
  let K : Set ℝ := {ν ∈ Set.Icc (0 : ℝ) μ | ∃ z ∈ spectrum ℂ (M ν), 0 ≤ z.re}
  have hK_ne : K.Nonempty := ⟨μ, Set.right_mem_Icc.mpr hμ.le, zμ, hzμ_spec, hzμ_pos.le⟩
  have hK_bdd : BddBelow K := ⟨0, fun _ h => h.1.1⟩
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro u ν hu hlim
    have hν_mem : ν ∈ Set.Icc (0 : ℝ) μ :=
      isClosed_Icc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k => (hu k).1)
    choose z hz_spec hz_re using fun k => (hu k).2
    have hz_ball : ∀ k, z k ∈ Metric.closedBall (0 : ℂ) R := fun k => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (u k) (hu k).1 (z k) (hz_spec k)
    obtain ⟨z₀, _, φ, hφ, hz_lim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hz_ball
    have hP_zero : ∀ k, P (u (φ k)) (z (φ k)) = 0 := fun k =>
      (mem_spectrum_iff_det_sub_eq_zero _ _).mp (hz_spec (φ k))
    have hP_lim : Filter.Tendsto (fun k => P (u (φ k)) (z (φ k))) Filter.atTop (nhds (P ν z₀)) :=
      hP_cont.continuousAt.tendsto.comp ((hlim.comp hφ.tendsto_atTop).prodMk_nhds hz_lim)
    have hPz0 : P ν z₀ = 0 := tendsto_nhds_unique hP_lim (by simp [hP_zero])
    have hz0_re : 0 ≤ z₀.re :=
      ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hz_lim) fun k => hz_re (φ k)
    exact ⟨hν_mem, z₀, (mem_spectrum_iff_det_sub_eq_zero _ _).mpr hPz0, hz0_re⟩
  let νstar : ℝ := sInf K
  have hνstar_K : νstar ∈ K := hK_closed.csInf_mem hK_ne hK_bdd
  have h0_not_K : (0 : ℝ) ∉ K := by
    rintro ⟨_, z, hz, hre⟩
    have hM0 : M 0 = J.map (algebraMap ℝ ℂ) := by simp [M]
    rw [hM0] at hz
    linarith [hJ z hz]
  have hνstar_pos : 0 < νstar :=
    lt_of_le_of_ne hνstar_K.1.1 (fun h0 => h0_not_K (h0 ▸ hνstar_K))
  -- Show EVERY eigenvalue of `M νstar` has `re ≤ 0` by approximating from below!
  have hνstar_re_le : ∀ z ∈ spectrum ℂ (M νstar), z.re ≤ 0 := by
    let u : ℕ → ℝ := fun k => νstar - νstar / (k + 2 : ℝ)
    have hu_lt : ∀ k, u k < νstar := fun k => by
      have : 0 < νstar / (k + 2 : ℝ) := by positivity
      linarith
    have hu_mem : ∀ k, u k ∈ Set.Icc (0 : ℝ) μ := fun k => by
      have h1 : νstar / (k + 2 : ℝ) ≤ νstar := div_le_self hνstar_pos.le (by linarith)
      exact ⟨by linarith, (hu_lt k).le.trans hνstar_K.1.2⟩
    have hu_not_K : ∀ k, u k ∉ K := fun k hk =>
      not_lt_of_ge (csInf_le hK_bdd hk) (hu_lt k)
    have hu_hurwitz : ∀ k, ∀ w ∈ spectrum ℂ (M (u k)), w.re < 0 := by
      intro k w hw
      by_contra hge
      push Not at hge
      exact hu_not_K k ⟨hu_mem k, w, hw, hge⟩
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds νstar) := by
      have hdiv : Filter.Tendsto (fun k : ℕ => νstar / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          refine this.congr fun k => ?_
          dsimp only [Function.comp_apply]
          push_cast
          ring
        simpa [div_eq_mul_inv] using h1.const_mul νstar
      simpa using tendsto_const_nhds.sub hdiv
    choose r hr_eval hr_root using fun k =>
      exists_roots_tuple (Matrix.charpoly_monic (M (u k)))
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    have hr_ball : ∀ k, r k ∈ Set.univ.pi (fun _ : Fin n => Metric.closedBall (0 : ℂ) R) := by
      intro k i _
      have hspec : r k i ∈ spectrum ℂ (M (u k)) :=
        (mem_spectrum_iff_isRoot_charpoly _ _).mpr (hr_root k i)
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (u k) (hu_mem k) (r k i) hspec
    obtain ⟨r₀, _, φ, hφ, hr_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin n => isCompact_closedBall (0 : ℂ) R).tendsto_subseq hr_ball
    intro z hz
    have hPz : P νstar z = 0 := (mem_spectrum_iff_det_sub_eq_zero _ _).mp hz
    have hlim1 : Filter.Tendsto (fun k => P (u (φ k)) z) Filter.atTop (nhds (P νstar z)) :=
      hP_cont.continuousAt.tendsto.comp
        ((hu_lim.comp hφ.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
    have hlim2 : Filter.Tendsto (fun k => ∏ i : Fin n, (z - r (φ k) i))
        Filter.atTop (nhds (∏ i : Fin n, (z - r₀ i))) := by
      have hprod_t : ∀ (s : Finset (Fin n)),
          Filter.Tendsto (fun k => ∏ i ∈ s, (z - r (φ k) i))
            Filter.atTop (nhds (∏ i ∈ s, (z - r₀ i))) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (tendsto_const_nhds.sub
            ((continuous_apply a).continuousAt.tendsto.comp hr_lim)).mul ih
      exact hprod_t Finset.univ
    have heq_seq : (fun k => P (u (φ k)) z) = (fun k => ∏ i : Fin n, (z - r (φ k) i)) := by
      funext k
      rw [hP_eval, hr_eval]
    rw [heq_seq] at hlim1
    have hprod0 : (∏ i : Fin n, (z - r₀ i)) = 0 := by
      rw [← hPz]
      exact tendsto_nhds_unique hlim2 hlim1
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hzi : z = r₀ i := sub_eq_zero.mp hi
    rw [hzi]
    have hri_lim : Filter.Tendsto (fun k => (r (φ k) i).re) Filter.atTop (nhds (r₀ i).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((continuous_apply i).continuousAt.tendsto.comp hr_lim)
    exact le_of_tendsto' hri_lim fun k =>
      (hu_hurwitz (φ k) (r (φ k) i)
        ((mem_spectrum_iff_isRoot_charpoly _ _).mpr (hr_root (φ k) i))).le
  have hνstar_lt : νstar < μ := by
    refine lt_of_le_of_ne hνstar_K.1.2 fun heq => ?_
    have hle := hνstar_re_le zμ (heq ▸ hzμ_spec)
    linarith
  obtain ⟨zstar, hzstar_spec, hzstar_ge⟩ := hνstar_K.2
  have hzstar_re : zstar.re = 0 := le_antisymm (hνstar_re_le zstar hzstar_spec) hzstar_ge
  have hzstar_eq : zstar = (zstar.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hzstar_re]
  have hω_ne : zstar.im ≠ 0 := by
    intro h0
    have hz0 : zstar = 0 := by rw [hzstar_eq, h0]; simp
    exact hzero_not_spec νstar hνstar_pos.le (hz0 ▸ hzstar_spec)
  have hconj : -((zstar.im : ℂ) * Complex.I) ∈ spectrum ℂ (M νstar) := by
    have hc := mem_spectrum_conj (J - νstar • diagonal d) hzstar_spec
    have hceq : starRingEnd ℂ zstar = -((zstar.im : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [hzstar_re]
    rwa [hceq] at hc
  exact ⟨νstar, hνstar_pos, hνstar_lt, zstar.im, hω_ne, hzstar_eq ▸ hzstar_spec, hconj⟩

end WantedExt.Biology.PrincipalMinorTuringWanted
