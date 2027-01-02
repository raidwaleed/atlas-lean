/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generating-function martingales of a Galton–Watson process

The Galton–Watson process `Z` is built from independent numbers of children `L n i` with a common
law `ν`: `Z 0 = 1`, and `Z (n + 1)` is the sum of the `L n i` over `i < Z n`. Let `f` be the
generating function of `ν`. `condExp_pow_and_martingale` states that for `s` in `[0, 1]` the
conditional expectation of `s ^ Z (n + 1)`, given `Z 0`, …, `Z n`, is `f s ^ Z n` almost surely, and
that `s n ^ Z n` is a martingale if the numbers `s n` in `[0, 1]` satisfy `f (s (n + 1)) = s n`.

Source: R. Lyons and Y. Peres, *Probability on Trees and Networks*, Section 5.1,
<https://rdlyons.pages.iu.edu/prbtree/book.pdf> (not read; unverified).
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExt.Probability.GaltonWatson

variable {Ω : Type*}

-- Random sums of numbers, with a random number of terms.
private theorem measurable_sum {m : MeasurableSpace Ω} {N : Ω → ℕ} (hN : Measurable N)
    {K : ℕ → Ω → ℕ} (hK : ∀ i, Measurable (K i)) :
    Measurable fun ω => ∑ i ∈ range (N ω), K i ω := by
  refine measurable_to_countable' fun a => ?_
  have h : (fun ω => ∑ i ∈ range (N ω), K i ω) ⁻¹' {a} =
      ⋃ k, N ⁻¹' {k} ∩ (fun ω => ∑ i ∈ range k, K i ω) ⁻¹' {a} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun k => (hN (measurableSet_singleton k)).inter
    ((Finset.measurable_fun_sum _ fun i _ => hK i) (measurableSet_singleton a))

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure ℕ} {L : ℕ → ℕ → Ω → ℕ}
  {Z : ℕ → Ω → ℕ}

-- The numbers of children in the generations before the `n`-th one.
private abbrev past (L : ℕ → ℕ → Ω → ℕ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ q ∈ {q : ℕ × ℕ | q.1 < n}, MeasurableSpace.comap (L q.1 q.2) ⊤

private theorem measurable_past (L : ℕ → ℕ → Ω → ℕ) {n k i : ℕ} (hk : k < n) :
    Measurable[past L n] (L k i) :=
  (comap_measurable (L k i)).mono
    (le_iSup₂_of_le (f := fun (q : ℕ × ℕ) (_ : q ∈ {q : ℕ × ℕ | q.1 < n}) =>
      MeasurableSpace.comap (L q.1 q.2) ⊤) (k, i) hk le_rfl) le_rfl

private theorem measurable_size (h0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ range (Z n ω), L n i ω) {n : ℕ} :
    ∀ k ≤ n, Measurable[past L n] (Z k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [show Z 0 = fun _ => 1 from funext h0]
    exact @measurable_const _ _ _ (past L n) _
  | succ k ih =>
    intro hk
    rw [show Z (k + 1) = fun ω => ∑ i ∈ range (Z k ω), L k i ω from funext (hZ k)]
    exact measurable_sum (ih (by omega)) fun i => measurable_past L (by omega)

-- For `s` in `[0, 1]`, the integral of `s ^ (L n 0 + ⋯ + L n (k - 1))` over an event `A` that
-- depends on the past only is `P A * f s ^ k`.
private theorem setIntegral_pow (hL : ∀ n i, Measurable (L n i))
    (hind : iIndepFun (fun q : ℕ × ℕ => L q.1 q.2) P) (hlaw : ∀ n i, P.map (L n i) = ν) {s : ℝ}
    {n : ℕ} {A : Set Ω} (hA : MeasurableSet[past L n] A) (k : ℕ) :
    ∫ ω in A, s ^ ∑ i ∈ range k, L n i ω ∂P = P.real A * pgf id ν s ^ k := by
  have hP := hind.isProbabilityMeasure
  have hle (q : ℕ × ℕ) : MeasurableSpace.comap (L q.1 q.2) ⊤ ≤ mΩ := (hL q.1 q.2).comap_le
  have hpast : past L n ≤ mΩ := iSup₂_le fun q _ => hle q
  have hindep : Indep (past L n)
      (⨆ q ∈ {q : ℕ × ℕ | q.1 = n}, MeasurableSpace.comap (L q.1 q.2) ⊤) P :=
    indep_iSup_of_disjoint hle hind (Set.disjoint_left.mpr fun q (h1 : q.1 < n) (h2 : q.1 = n) =>
      absurd h1 (by omega))
  have hsum : Measurable[⨆ q ∈ {q : ℕ × ℕ | q.1 = n}, MeasurableSpace.comap (L q.1 q.2) ⊤]
      fun ω => ∑ i ∈ range k, L n i ω := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (comap_measurable (L n i)).mono
      (le_iSup₂_of_le (f := fun (q : ℕ × ℕ) (_ : q ∈ {q : ℕ × ℕ | q.1 = n}) =>
        MeasurableSpace.comap (L q.1 q.2) ⊤) (n, i) rfl le_rfl) le_rfl
  have hpow : Measurable fun m : ℕ => s ^ m := measurable_from_nat
  have h1 : IndepFun (A.indicator fun _ => (1 : ℝ)) (fun ω => s ^ ∑ i ∈ range k, L n i ω) P := by
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hindep ?_) ?_
    · exact (hpow.comp hsum).comap_le
    · have h (m : MeasurableSpace Ω) (hA : MeasurableSet[m] A) :
          Measurable[m] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
      exact (h _ hA).comap_le
  have hA' := hpast _ hA
  have hms : Measurable fun ω => s ^ ∑ i ∈ range k, L n i ω :=
    hpow.comp (Finset.measurable_fun_sum _ fun i _ => hL n i)
  have h2 := h1.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator hA').aestronglyMeasurable hms.aestronglyMeasurable
  have h3 (ω : Ω) : A.indicator (fun _ => (1 : ℝ)) ω * s ^ ∑ i ∈ range k, L n i ω =
      A.indicator (fun ω => s ^ ∑ i ∈ range k, L n i ω) ω := by
    by_cases h : ω ∈ A <;> simp [h]
  simp_rw [h3] at h2
  rw [integral_indicator hA'] at h2
  rw [h2, integral_indicator_const _ hA', smul_eq_mul, mul_one]
  congr 1
  -- The generating function of a sum of `k` independent numbers.
  have hrow : iIndepFun (fun i => L n i) P :=
    hind.precomp (g := fun i => (n, i)) fun i j h => (Prod.mk.inj h).2
  have h4 (ω : Ω) : s ^ ∑ i ∈ range k, L n i ω = ∏ i : Fin k, s ^ L n i ω := by
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_range]
  have h5 (i : ℕ) : ∫ ω, s ^ L n i ω ∂P = pgf id ν s := by
    rw [← hlaw n i]
    exact (integral_map (hL n i).aemeasurable hpow.aestronglyMeasurable).symm
  simp_rw [h4]
  rw [(hrow.precomp Fin.val_injective).integral_fun_prod_comp (fun i => (hL n i).aemeasurable)
    fun i => hpow.aestronglyMeasurable]
  simp only [h5, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Generating-function martingales of a Galton–Watson process.** On a probability space let
`L n i`, for natural numbers `n` and `i`, be independent random variables with values in `ℕ` and the
common law `ν`, the numbers of children. Let `Z 0 = 1` and let `Z (n + 1)` be the sum of the `L n i`
over the `i < Z n`, which is `0` if `Z n = 0`. Let `G n` be the σ-algebra generated by `Z 0`, …,
`Z n`, and let `f s = ∑ k, ν {k} * s ^ k`, for `s` in `[0, 1]`, be the generating function of `ν`,
with `0 ^ 0 = 1`. Then `G` is a filtration, and:

1. for every `s` in `[0, 1]` and every `n`, almost surely `E (s ^ Z (n + 1) | G n) = f s ^ Z n`;
2. if `s 0`, `s 1`, … in `[0, 1]` satisfy `f (s (n + 1)) = s n` for every `n`, then the sequence
   `s n ^ Z n` is a martingale with respect to `G`, with values in `[0, 1]`.

Source: R. Lyons and Y. Peres, *Probability on Trees and Networks*, Section 5.1,
<https://rdlyons.pages.iu.edu/prbtree/book.pdf> (not read; unverified). The proof is derived
here. -/
theorem condExp_pow_and_martingale (hL : ∀ n i, Measurable (L n i))
    (hind : iIndepFun (fun q : ℕ × ℕ => L q.1 q.2) P) (hlaw : ∀ n i, P.map (L n i) = ν)
    (h0 : ∀ ω, Z 0 ω = 1) (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ range (Z n ω), L n i ω) :
    ∃ G : Filtration ℕ mΩ, (∀ n, G n = ⨆ k ≤ n, MeasurableSpace.comap (Z k) ⊤) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ n,
        P[fun ω => s ^ Z (n + 1) ω | G n] =ᵐ[P] fun ω => pgf id ν s ^ Z n ω) ∧
      ∀ s : ℕ → ℝ, (∀ n, s n ∈ Set.Icc (0 : ℝ) 1) → (∀ n, pgf id ν (s (n + 1)) = s n) →
        Martingale (fun n ω => s n ^ Z n ω) G P ∧ ∀ n ω, s n ^ Z n ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hP := hind.isProbabilityMeasure
  have hpast (n : ℕ) : past L n ≤ mΩ := iSup₂_le fun q _ => (hL q.1 q.2).comap_le
  have hZm (n : ℕ) : Measurable (Z n) := (measurable_size h0 hZ n le_rfl).mono (hpast n) le_rfl
  have hpow (s : ℝ) : Measurable fun m : ℕ => s ^ m := measurable_from_nat
  let G : Filtration ℕ mΩ :=
    { seq := fun n => ⨆ k ≤ n, MeasurableSpace.comap (Z k) ⊤
      mono' := fun m n hmn => iSup₂_le fun k hk =>
        le_iSup₂_of_le (f := fun k (_ : k ≤ n) => MeasurableSpace.comap (Z k) ⊤) k (hk.trans hmn)
          le_rfl
      le' := fun n => iSup₂_le fun k _ => (hZm k).comap_le }
  have hGpast (n : ℕ) : G n ≤ past L n :=
    iSup₂_le fun k hk => (measurable_size h0 hZ k hk).comap_le
  have hZG (n : ℕ) : Measurable[G n] (Z n) := (comap_measurable (Z n)).mono
    (le_iSup₂_of_le (f := fun k (_ : k ≤ n) => MeasurableSpace.comap (Z k) ⊤) n le_rfl le_rfl)
    le_rfl
  have hmem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (ω : Ω) :
      s ^ Z n ω ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hs.1 _, pow_le_one₀ hs.1 hs.2⟩
  have hint {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
      Integrable (fun ω => s ^ Z n ω) P :=
    integrable_pow_of_abs_le_one (hZm n) (by rw [abs_of_nonneg hs.1]; exact hs.2)
  have hν : IsProbabilityMeasure ν := by
    rw [← hlaw 0 0]
    exact (Measure.isProbabilityMeasure_map_iff (hL 0 0).aemeasurable).mpr hP
  have hf {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : pgf id ν s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun k => pow_nonneg hs.1 _, ?_⟩
    have h1 := integral_mono (integrable_pow_of_abs_le_one (μ := ν) measurable_id
      (by rw [abs_of_nonneg hs.1]; exact hs.2)) (integrable_const (1 : ℝ))
        fun k => pow_le_one₀ hs.1 hs.2
    rwa [integral_const, probReal_univ, one_smul] at h1
  have hcond {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
      P[fun ω => s ^ Z (n + 1) ω | G n] =ᵐ[P] fun ω => pgf id ν s ^ Z n ω := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (G.le n) (hint hs (n + 1))
      (fun _ _ _ => (hint (hf hs) n).integrableOn) (fun A hA _ => ?_)
      ((hpow _).comp (hZG n)).stronglyMeasurable.aestronglyMeasurable).symm
    -- Split `A` by the value of `Z n`.
    have hAk (k : ℕ) : MeasurableSet[G n] (A ∩ Z n ⁻¹' {k}) :=
      hA.inter (hZG n (measurableSet_singleton k))
    have hU : A = ⋃ k, A ∩ Z n ⁻¹' {k} := by
      ext ω
      simp
    have hdisj : Pairwise (Function.onFun Disjoint fun k => A ∩ Z n ⁻¹' {k}) := fun j k hjk =>
      Set.disjoint_left.mpr fun ω h1 h2 => hjk (h1.2.symm.trans h2.2)
    rw [hU, integral_iUnion (fun k => G.le n _ (hAk k)) hdisj (hint (hf hs) n).integrableOn,
      integral_iUnion (fun k => G.le n _ (hAk k)) hdisj (hint hs (n + 1)).integrableOn]
    refine tsum_congr fun k => ?_
    have h1 : ∫ ω in A ∩ Z n ⁻¹' {k}, s ^ Z (n + 1) ω ∂P =
        ∫ ω in A ∩ Z n ⁻¹' {k}, s ^ ∑ i ∈ range k, L n i ω ∂P :=
      setIntegral_congr_fun (G.le n _ (hAk k)) fun ω hω => by
        simp only [hZ, show Z n ω = k from hω.2]
    have h2 : ∫ ω in A ∩ Z n ⁻¹' {k}, pgf id ν s ^ Z n ω ∂P =
        ∫ _ in A ∩ Z n ⁻¹' {k}, pgf id ν s ^ k ∂P :=
      setIntegral_congr_fun (G.le n _ (hAk k)) fun ω hω => by
        simp only [show Z n ω = k from hω.2]
    rw [h1, h2, setIntegral_pow hL hind hlaw (hGpast n _ (hAk k)), setIntegral_const, smul_eq_mul]
  refine ⟨G, fun _ => rfl, fun s hs n => hcond hs n, fun s hs hsf => ⟨?_, fun n => hmem (hs n) n⟩⟩
  refine martingale_nat (fun n => ((hpow _).comp (hZG n)).stronglyMeasurable)
    (fun n => hint (hs n) n) fun n => ?_
  have h1 := hcond (hs (n + 1)) n
  rw [hsf n] at h1
  exact h1.symm

end MathlibExt.Probability.GaltonWatson
