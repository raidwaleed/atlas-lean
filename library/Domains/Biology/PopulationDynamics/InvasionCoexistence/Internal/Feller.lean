/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.ShortTime
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ}

/- Bound two payoffs together, only when the modes agree. Later these are the two
signs of the same payoff, each less a small multiple of the Lyapunov function. -/
private def Paired (p q : State n m → ℝ) (A B : ℝ) : Prop :=
  ∀ z w, z.2 = w.2 → p z + q w ≤ A * gap z.1 w.1 + B

private def mode (k : Fin m) : Set (State n m) := {z | z.2 = k}

private lemma continuous_gap : Continuous fun v : (Fin n → ℝ≥0) × (Fin n → ℝ≥0) =>
    gap v.1 v.2 := by
  unfold gap
  exact continuous_finsetSum _ fun i _ =>
    ((NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_fst)).sub
      (NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_snd))).pow 2

private lemma gap_nn (x y : Fin n → ℝ≥0) : 0 ≤ gap x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma gap_pos_or_eq (x y : Fin n → ℝ≥0) : 0 < gap x y ∨ x = y := by
  have hn (i : Fin n) (_ : i ∈ Finset.univ) := sq_nonneg ((x i : ℝ) - y i)
  rcases (Finset.sum_nonneg hn).eq_or_lt with he | ht
  · right
    funext i
    exact NNReal.eq (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hn).mp he.symm i (Finset.mem_univ i))))
  · exact Or.inl ht

private lemma mode_measurable (l : Fin m) : MeasurableSet (mode (n := n) l) :=
  measurableSet_eq_fun measurable_snd measurable_const

section Comparison

variable {μ ν : Measure (State n m)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p q : State n m → ℝ} {L A B : ℝ}

/- Match the smaller mass. The unmatched part only needs an upper bound on each payoff. -/
private lemma match_mass {a b u v H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ≤ L) (hv : v ≤ L)
    (hH : 0 ≤ H) (h : u + v ≤ H) : a * u + b * v ≤ a * H + L * |a - b| := by
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith only [mul_le_mul_of_nonneg_left h hb,
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hba), mul_le_mul_of_nonneg_right hba hH]
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith only [mul_le_mul_of_nonneg_left h ha,
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hab)]

private lemma marginal {k : Fin m} {ρ : Measure (State n m × State n m)} [IsProbabilityMeasure ρ]
    {f : State n m × State n m → State n m} (hf : Measurable f)
    (hμ : ρ.map f = ProbabilityTheory.cond μ (mode k)) (hp : Integrable p μ) :
    (∀ᵐ w ∂ρ, (f w).2 = k) ∧ Integrable (fun w => p (f w)) ρ ∧
      (∫ z in mode k, p z ∂μ) = μ.real (mode k) * (∫ w, p (f w) ∂ρ) := by
  have hn : μ (mode k) ≠ 0 := by
    intro hz
    have hm : ρ.map f univ = 0 := by rw [hμ, cond_eq_zero_of_meas_eq_zero hz]; rfl
    rw [Measure.map_apply hf .univ, preimage_univ, measure_univ] at hm
    exact one_ne_zero hm
  have hi : Integrable p (ρ.map f) := by
    rw [hμ, ProbabilityTheory.cond]
    exact hp.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hn)
  refine ⟨ae_of_ae_map hf.aemeasurable (p := fun z => z ∈ mode k) ?_, hi.comp_measurable hf, ?_⟩
  · rw [hμ]
    exact ae_cond_mem (mode_measurable _)
  · rw [← integral_map hf.aemeasurable hi.aestronglyMeasurable, hμ, ProbabilityTheory.cond,
      integral_smul_measure, smul_eq_mul, Measure.real, ENNReal.toReal_inv,
      mul_inv_cancel_left₀ (ENNReal.toReal_pos hn (measure_ne_top _ _)).ne']

private lemma stay {k : Fin m} {ρ : Measure (State n m × State n m)} [IsProbabilityMeasure ρ]
    {G : Set (State n m × State n m)} (hG : MeasurableSet G)
    (hμ : ρ.map Prod.fst = ProbabilityTheory.cond μ (mode k))
    (hν : ρ.map Prod.snd = ProbabilityTheory.cond ν (mode k))
    (hg : IntegrableOn (fun w => gap w.1.1 w.2.1) G ρ)
    (hp : Integrable p μ) (hq : Integrable q ν) (hpL : ∀ z, p z ≤ L) (hqL : ∀ z, q z ≤ L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (h : Paired p q A B) :
    (∫ z in mode k, p z ∂μ) + (∫ z in mode k, q z ∂ν) ≤
      μ.real (mode k) * (B + (A * (∫ w in G, gap w.1.1 w.2.1 ∂ρ) +
        2 * L * ρ.real Gᶜ)) + L * |μ.real (mode k) - ν.real (mode k)| := by
  obtain ⟨h₁, ip, ep⟩ := marginal measurable_fst hμ hp
  obtain ⟨h₂, iq, eq⟩ := marginal measurable_snd hν hq
  let u (w : State n m × State n m) := p w.1 + q w.2
  have iu : Integrable u ρ := ip.add iq
  let J := A * (∫ w in G, gap w.1.1 w.2.1 ∂ρ) + 2 * L * ρ.real Gᶜ
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg hA (integral_nonneg fun _ => gap_nn _ _))
    (mul_nonneg (by positivity) measureReal_nonneg)
  have hg' : (∫ w in G, u w ∂ρ) ≤ A * (∫ w in G, gap w.1.1 w.2.1 ∂ρ) + B := by
    calc
      _ ≤ ∫ w in G, A * gap w.1.1 w.2.1 + B ∂ρ := by
        refine integral_mono_ae iu.integrableOn ((hg.const_mul A).add (integrable_const B)) ?_
        filter_upwards [ae_restrict_of_ae h₁, ae_restrict_of_ae h₂] with w hw hw'
        exact h _ _ (hw.trans hw'.symm)
      _ ≤ _ := by
        rw [integral_add (hg.const_mul A) (integrable_const B), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        exact add_le_add_right (mul_le_of_le_one_left hB measureReal_le_one) _
  have hc : (∫ w in Gᶜ, u w ∂ρ) ≤ 2 * L * ρ.real Gᶜ := by
    calc
      _ ≤ ∫ _ in Gᶜ, 2 * L ∂ρ := integral_mono iu.integrableOn (integrable_const _) fun w =>
        (add_le_add (hpL w.1) (hqL w.2)).trans_eq (two_mul L).symm
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hu : (∫ w, p w.1 ∂ρ) + (∫ w, q w.2 ∂ρ) ≤ B + J := by
    rw [← integral_add ip iq, ← integral_add_compl hG iu]
    dsimp [J]
    linarith only [hg', hc]
  have hu₁ : (∫ w, p w.1 ∂ρ) ≤ L := by
    simpa using integral_mono ip (integrable_const L) (fun w => hpL w.1)
  have hu₂ : (∫ w, q w.2 ∂ρ) ≤ L := by
    simpa using integral_mono iq (integrable_const L) (fun w => hqL w.2)
  rw [ep, eq]
  exact match_mass measureReal_nonneg measureReal_nonneg hu₁ hu₂ (add_nonneg hB hJ) hu

/- On switching, take a supremum over a small ball. The lower cutoff keeps the
cost of discarding its complement bounded, even for payoffs unbounded below. -/
private lemma local_cap (l : Fin m) {x : Fin n → ℝ≥0} {r e : ℝ}
    (ht : μ.real {z | r ≤ gap z.1 x} ≤ e) (hp : Integrable p μ) (hpL : ∀ z, p z ≤ L)
    (hL : 0 ≤ L) : ∃ c : ℝ, c ≤ L ∧
      (∫ z in mode l, p z ∂μ) ≤ μ.real (mode l) * c + 2 * L * e ∧
      ∀ b : ℝ, -L ≤ b → (∀ z : State n m, z.2 = l → gap z.1 x < r → p z ≤ b) → c ≤ b := by
  let S := insert (-L) (p '' {z | z.2 = l ∧ gap z.1 x < r})
  have hS : ∀ c ∈ S, c ≤ L := by
    rintro c (rfl | ⟨z, _, rfl⟩)
    · exact neg_le_self hL
    · exact hpL _
  have hS' : BddAbove S := ⟨L, hS⟩
  have hm : -L ∈ S := Or.inl rfl
  refine ⟨sSup S, csSup_le ⟨_, hm⟩ hS, ?_, ?_⟩
  · let T := {z : State n m | r ≤ gap z.1 x}
    have hT : MeasurableSet T := measurableSet_le measurable_const
      (continuous_gap.comp (continuous_fst.prodMk continuous_const)).measurable
    have hI : Integrable (T.indicator (fun _ => 2 * L)) (μ.restrict (mode l)) :=
      (integrable_const _).indicator hT
    calc
      _ ≤ ∫ z in mode l, sSup S + T.indicator (fun _ => 2 * L) z ∂μ := by
        refine setIntegral_mono_on hp.integrableOn ((integrable_const _).add hI)
          (mode_measurable _) fun z hz => ?_
        by_cases h : z ∈ T
        · rw [indicator_of_mem h]
          linarith only [hpL z, le_csSup hS' hm]
        · rw [indicator_of_notMem h, add_zero]
          exact le_csSup hS' (Or.inr ⟨z, ⟨hz, lt_of_not_ge h⟩, rfl⟩)
      _ ≤ _ := by
        rw [integral_add (integrable_const _) hI, integral_indicator hT, setIntegral_const,
          setIntegral_const, smul_eq_mul, smul_eq_mul, measureReal_restrict_apply hT,
          mul_comm _ (2 * L)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          ((measureReal_mono inter_subset_left).trans ht) (by positivity)) _
  · intro b hb h
    refine csSup_le ⟨_, hm⟩ ?_
    rintro c (rfl | ⟨z, ⟨hz, hr⟩, rfl⟩)
    · exact hb
    · exact h z hz hr

private lemma gap_three (a x y b : Fin n → ℝ≥0) :
    gap a b ≤ 3 * (gap a x + gap x y + gap b y) := by
  simp only [gap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have aux (u v w : ℝ) : (u + v - w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    linarith only [sq_nonneg (u - v), sq_nonneg (u + w), sq_nonneg (v + w)]
  convert aux ((a i : ℝ) - x i) ((x i : ℝ) - y i) ((b i : ℝ) - y i) using 2
  ring

private lemma switch {l : Fin m} {x y : Fin n → ℝ≥0} {r e : ℝ}
    (ht : μ.real {z | r ≤ gap z.1 x} ≤ e) (ht' : ν.real {z | r ≤ gap z.1 y} ≤ e)
    (hp : Integrable p μ) (hq : Integrable q ν) (hpL : ∀ z, p z ≤ L) (hqL : ∀ z, q z ≤ L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hr : 0 < r) (h : Paired p q A B) :
    (∫ z in mode l, p z ∂μ) + (∫ z in mode l, q z ∂ν) ≤
      μ.real (mode l) * (A * (3 * gap x y + 6 * r) + B) +
        4 * L * e + L * |μ.real (mode l) - ν.real (mode l)| := by
  obtain ⟨a, ha, hi, hsup⟩ := local_cap l ht hp hpL hL
  obtain ⟨b, hb, hj, hsup'⟩ := local_cap l ht' hq hqL hL
  let H := A * (3 * gap x y + 6 * r) + B
  have hH : 0 ≤ H := by have := gap_nn x y; unfold H; positivity
  have hab : a + b ≤ H := by
    refine le_sub_iff_add_le.mp (hsup _ (by linarith only [hb, hH]) ?_)
    intro z hz hrz
    apply le_sub_comm.mp
    apply hsup' _ (by linarith only [hpL z, hH])
    intro w hw hrw
    rw [le_sub_iff_add_le, add_comm]
    refine (h z w (hz.trans hw.symm)).trans (add_le_add_left ?_ _)
    apply mul_le_mul_of_nonneg_left _ hA
    linarith only [gap_three z.1 x y w.1, hrz, hrw]
  have hmass := match_mass (a := μ.real (mode l)) (b := ν.real (mode l))
    measureReal_nonneg measureReal_nonneg ha hb hH hab
  unfold H at hmass
  linarith only [hi, hj, hmass]

omit [IsProbabilityMeasure μ] in
private lemma integral_modes (hp : Integrable p μ) :
    ∑ l : Fin m, (∫ z in mode l, p z ∂μ) = ∫ z, p z ∂μ := by
  have hd : Pairwise (Function.onFun Disjoint (mode (n := n) (m := m))) := by
    intro i j hij
    exact disjoint_left.mpr fun z (hi : z.2 = i) (hj : z.2 = j) => hij (hi.symm.trans hj)
  have hu : (⋃ l : Fin m, mode (n := n) l) = univ :=
    eq_univ_of_forall fun z => mem_iUnion.mpr ⟨z.2, rfl⟩
  rw [← integral_iUnion_fintype mode_measurable hd (fun _ => hp.integrableOn), hu,
    Measure.restrict_univ]

/- The discrepancy of the mass left in the initial mode is at most the sum
of the discrepancies of the switching probabilities. -/
private lemma sum_modes {k : Fin m} {H J E : ℝ}
    (hp : Integrable p μ) (hq : Integrable q ν) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hE' : ∀ l, k ≠ l → |μ.real (mode l) - ν.real (mode l)| ≤ E)
    (h : ∀ l, (∫ z in mode l, p z ∂μ) + (∫ z in mode l, q z ∂ν) ≤
      μ.real (mode l) * H + J + L * |μ.real (mode l) - ν.real (mode l)|) :
    (∫ z, p z ∂μ) + (∫ z, q z ∂ν) ≤ H + m * (J + 2 * L * E) := by
  have total (σ : Measure (State n m)) [IsProbabilityMeasure σ] :
      ∑ l, σ.real (mode l) = 1 := by
    simpa [setIntegral_const] using integral_modes (μ := σ) (integrable_const (1 : ℝ))
  let f (l : Fin m) := μ.real (mode l) - ν.real (mode l)
  let s := Finset.univ.erase k
  have hf : (∑ l ∈ s, f l) + f k = 0 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    simp only [f, Finset.sum_sub_distrib, total, sub_self]
  have hs : (∑ l ∈ s, |f l|) ≤ m * E := by
    calc
      _ ≤ ∑ _ ∈ s, E := Finset.sum_le_sum fun l hl => hE' l (Finset.mem_erase.mp hl).1.symm
      _ ≤ ∑ _ : Fin m, E := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hE
      _ = _ := by simp
  have hsum : ∑ l, |f l| ≤ 2 * m * E := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have hk : |f k| = |∑ l ∈ s, f l| := by
      rw [show f k = -(∑ l ∈ s, f l) by linarith only [hf], abs_neg]
    rw [hk]
    change (∑ l ∈ s, |f l|) + _ ≤ _
    linarith only [hs, Finset.abs_sum_le_sum_abs f s]
  have hi := Finset.sum_le_sum (s := Finset.univ) fun l _ => h l
  rw [Finset.sum_add_distrib, integral_modes hp, integral_modes hq, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, total, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hi
  have he := mul_le_mul_of_nonneg_left hsum hL
  unfold f at he
  linarith only [hi, he]

end Comparison

/- A common quadratic modulus with a small additive error. On the compact set of
pairs where the error alone does not suffice, the gap is bounded away from zero. -/
private lemma modulus {ι : Type} [Finite ι] {M : Set (Fin n → ℝ≥0)} (hM : IsCompact M)
    {f : ι → (Fin n → ℝ≥0) → ℝ} (hf : ∀ i, Continuous (f i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i, ∀ x ∈ M, |f i x| ≤ D ∧
      ∀ y ∈ M, |f i x - f i y| ≤ D * gap x y + δ := by
  have aux (i : ι) : ∃ d : ℝ, ∀ x ∈ M, |f i x| ≤ d ∧
      ∀ y ∈ M, |f i x - f i y| ≤ d * gap x y + δ := by
    obtain ⟨R, hR⟩ := hM.exists_bound_of_continuousOn (hf i).continuousOn
    simp only [Real.norm_eq_abs] at hR
    have hc : IsCompact ((M ×ˢ M) ∩ {v | δ ≤ |f i v.1 - f i v.2|}) :=
      (hM.prod hM).inter_right (isClosed_le continuous_const
        (((hf i).comp continuous_fst).sub ((hf i).comp continuous_snd)).abs)
    obtain ⟨r, hr, hr'⟩ := hc.exists_forall_le' continuous_gap.continuousOn (a := 0) (by
      rintro ⟨x, y⟩ ⟨_, h⟩
      rcases gap_pos_or_eq x y with hxy | rfl
      · exact hxy
      · simp [hδ.not_ge] at h)
    let d := max 0 (max R (2 * R / r))
    have hd : 0 ≤ d := le_max_left _ _
    refine ⟨d, fun x hx => ⟨(hR _ hx).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩⟩
    intro y hy
    rcases le_total |f i x - f i y| δ with h | h
    · exact h.trans (le_add_of_nonneg_left (mul_nonneg hd (gap_nn x y)))
    have hd' : 2 * R / r ≤ d := (le_max_right _ _).trans (le_max_right _ _)
    calc
      _ ≤ 2 * R := by linarith only [abs_sub (f i x) (f i y), hR x hx, hR y hy]
      _ ≤ d * r := (div_le_iff₀ hr).mp hd'
      _ ≤ d * gap x y := mul_le_mul_of_nonneg_left (hr' (x, y) ⟨⟨hx, hy⟩, h⟩) hd
      _ ≤ _ := le_add_of_nonneg_right hδ.le
  choose d hd using aux
  obtain ⟨D, hD⟩ := Finite.exists_le d
  refine ⟨max 1 D, le_max_left _ _, fun i x hx => ?_⟩
  have hle := (hD i).trans (le_max_right 1 D)
  exact ⟨(hd i x hx).1.trans hle, fun y hy => (hd i x hx).2 y hy |>.trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hle (gap_nn x y)) _)⟩

/- The growth rate C is fixed before the bound R on the quadratic coefficient.
Only the step size must shrink when R grows. This lets one threshold work up to
the final time, even though the quadratic coefficient grows at every step. -/
private lemma step (hd : Regular d) (hK : Solves d K) {M : Set (Fin n → ℝ≥0)}
    (hM : IsCompact M) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∃ h₀ : ℝ≥0, 0 < h₀ ∧
      ∀ h : ℝ≥0, 0 < h → h < h₀ → ∀ x ∈ M, ∀ y ∈ M, ∀ k,
      ∀ p q : State n m → ℝ, Integrable p (K h (x, k)) → Integrable q (K h (y, k)) →
      (∀ z, p z ≤ L) → (∀ z, q z ≤ L) → ∀ A B : ℝ, 1 ≤ A → A ≤ R → 0 ≤ B → Paired p q A B →
      (∫ z, p z ∂K h (x, k)) + (∫ z, q z ∂K h (y, k)) ≤
        A * (1 + C * h) * gap x y + B + δ * h := by
  obtain ⟨η, hη, hηδ⟩ := exists_pos_mul_lt hδ ((m : ℝ) * (2 + 6 * L))
  obtain ⟨D, hD, hq⟩ := modulus (ι := Fin m × Fin m) hM
    (f := fun kl x => d.q x kl.1 kl.2) (fun kl => hd.rate_continuous _ _) hη
  obtain ⟨C, hC, hc⟩ := short_coupling hd hK hM
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let Q := D + 1
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨m * (C + 2 * Q + 2 * L * D), by positivity, fun R hR => ?_⟩
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨r, hr, hrr⟩ := exists_pos_mul_lt hη (6 * Q * R)
  obtain ⟨e₀, he₀, heη⟩ := exists_pos_mul_lt hη (R + 4 * L)
  let e := min 1 e₀
  have he : 0 < e := lt_min one_pos he₀
  have hsmall : (R + 4 * L) * e ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans heη.le
  have he' : e ≤ η := (le_mul_of_one_le_left he.le (by linarith only [hR, hL])).trans hsmall
  obtain ⟨h₁, hh₁, tail⟩ := short_tail hd hK hM hr he
  obtain ⟨h₂, hh₂, rate⟩ := short_rate hd hK hM he
  obtain ⟨h₃, hh₃, coupling⟩ := hc e he
  refine ⟨min h₁ (min h₂ h₃), lt_min hh₁ (lt_min hh₂ hh₃), ?_⟩
  intro h hh hh' x hx y hy k p q ip iq hpL hqL A B hA hAR hB hpq
  have := hK.markov h
  have hh₀ : 0 ≤ (h : ℝ) := h.coe_nonneg
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hg := gap_nn x y
  have tr := tail h hh (lt_min_iff.mp hh').1
  have hrates := rate h hh (lt_min_iff.mp (lt_min_iff.mp hh').2).1
  let μ := K h (x, k)
  let ν := K h (y, k)
  let H := A * gap x y + B
  let J := (A * (C + 2 * Q) * gap x y + 2 * η) * h
  let E := (D * gap x y + 3 * η) * h
  have hJ : 0 ≤ J := by unfold J; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hdif (l : Fin m) (hkl : k ≠ l) : |μ.real (mode l) - ν.real (mode l)| ≤ E := by
    have hx' := abs_le.mp (hrates x hx k l hkl)
    have hy' := abs_le.mp (hrates y hy k l hkl)
    have hq' : |d.q x k l - d.q y k l| ≤ D * gap x y + η := (hq (k, l) x hx).2 y hy
    have hq₁ := mul_le_mul_of_nonneg_left (abs_le.mp hq').1 hh₀
    have hq₂ := mul_le_mul_of_nonneg_left (abs_le.mp hq').2 hh₀
    unfold μ ν mode E
    apply abs_le.mpr
    constructor <;> linarith only [hx'.1, hx'.2, hy'.1, hy'.2, hq₁, hq₂,
      mul_le_mul_of_nonneg_right he' hh₀]
  have hmode (l : Fin m) : (∫ z in mode l, p z ∂μ) + (∫ z in mode l, q z ∂ν) ≤
      μ.real (mode l) * H + J + L * |μ.real (mode l) - ν.real (mode l)| := by
    rcases eq_or_ne k l with rfl | hkl
    · obtain ⟨ρ, G, hρ, hG, hμ, hν, hbad, hgi, hcost⟩ :=
        coupling h hh (lt_min_iff.mp (lt_min_iff.mp hh').2).2 x hx y hy k
      refine (stay hG hμ hν hgi ip iq hpL hqL hA₀ hB hL hpq).trans (add_le_add_left ?_ _)
      calc
        _ ≤ μ.real (mode k) * (H + J) := by
          apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
          have hε : (A + 2 * L) * e ≤ η :=
            (mul_le_mul_of_nonneg_right (by linarith only [hAR, hL]) he.le).trans hsmall
          unfold H J
          linarith only [mul_le_mul_of_nonneg_left hcost hA₀,
            mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2 * L by positivity),
            mul_le_mul_of_nonneg_right hε hh₀, mul_nonneg hη.le hh₀,
            show 0 ≤ A * Q * gap x y * h by positivity]
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add_right (mul_le_of_le_one_left hJ measureReal_le_one) _
    · have hm : μ.real (mode l) ≤ Q * h := by
        have hq' : d.q x k l ≤ D := (le_abs_self _).trans (hq (k, l) x hx).1
        have he₁ : e ≤ 1 := min_le_left _ _
        unfold μ mode Q
        linarith only [(abs_le.mp (hrates x hx k l hkl)).2,
          mul_le_mul_of_nonneg_left hq' hh₀, mul_le_mul_of_nonneg_right he₁ hh₀]
      refine (switch (l := l) (tr x hx k) (tr y hy k) ip iq hpL hqL hA₀ hB hL hr hpq).trans
        (add_le_add_left ?_ _)
      have hr' : 6 * Q * A * r ≤ η :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAR (by positivity)) hr.le).trans
          hrr.le
      have he'' : 4 * L * e ≤ η :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR₀) he.le).trans hsmall
      have hcost := mul_le_mul_of_nonneg_right hm
        (show 0 ≤ A * (2 * gap x y + 6 * r) by positivity)
      change μ.real (mode l) * _ + _ ≤ _
      unfold H J
      linarith only [hcost, mul_le_mul_of_nonneg_right hr' hh₀,
        mul_le_mul_of_nonneg_right he'' hh₀, show 0 ≤ A * C * gap x y * h by positivity]
  refine (sum_modes ip iq hL hE hdif hmode).trans ?_
  have hscale := le_mul_of_one_le_left
    (show 0 ≤ (m : ℝ) * L * D * gap x y * h by positivity) hA
  unfold H J E
  linarith only [hscale, mul_le_mul_of_nonneg_right hηδ.le hh₀]

private lemma barrier_estimate (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, ∀ z : State n m,
      Integrable (fun w => U (coords w.1)) (K t z) ∧
        (∫ w, U (coords w.1) ∂K t z) ≤ U (coords z.1) + C * t := by
  obtain ⟨C, γ, hC, hγ, hdU⟩ := hU.drift
  have hn (x : Fin n → ℝ≥0) : 0 ≤ U (coords x) := zero_le_one.trans (hU.one_le x)
  exact ⟨C, hC.le, lyapunov_mean hd hK hU.smooth hn hU.proper hC.le fun z => (hdU z).trans
    (sub_le_self _ (mul_nonneg (mul_nonneg hγ.le (hn _)) (zero_le_one.trans (one_le_control d z))))⟩

/- Divide the prescribed time into equal steps after fixing the common threshold. -/
private lemma subdivide {P : ℝ≥0 → Prop} {t h₀ : ℝ≥0} (hh₀ : 0 < h₀) (hzero : P 0)
    (hstep : ∀ h : ℝ≥0, 0 < h → h < h₀ → ∀ s ≤ t, P s → P (h + s)) : P t := by
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with ht | ht
  · rwa [← ht]
  obtain ⟨N, hN⟩ := exists_nat_gt (t / h₀)
  have hN₀ : 0 < (N : ℝ≥0) := lt_of_le_of_lt zero_le hN
  let h := t / N
  have hh : 0 < h := div_pos ht hN₀
  have hh' : h < h₀ := (div_lt_iff₀ hN₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hh₀).mp hN)
  have aux (i : ℕ) (hi : i * h ≤ t) : P (i * h) := by
    induction i with
    | zero => simpa using hzero
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm] at hi ⊢
      have hs : i * h ≤ t := (le_add_self).trans hi
      exact hstep h hh hh' _ hs (ih hs)
  have heq : N * h = t := by unfold h; rw [mul_comm, div_mul_cancel₀ _ hN₀.ne']
  simpa only [heq] using aux N heq.le

/- For the payoff at time s, the barrier dominates outside M. Inside M, one
short step costs at most εh in the comparison and εC₀h for each barrier term. -/
private lemma envelope (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (t : ℝ≥0) (φ : BoundedContinuousFunction (State n m) ℝ) :
    ∃ D : ℝ, ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ (x y : Fin n → ℝ≥0) (k : Fin m),
      (∫ z, φ z ∂K t (x, k)) - (∫ z, φ z ∂K t (y, k)) ≤
        A * gap x y + ε * (D + U (coords x) + U (coords y)) := by
  obtain ⟨C₀, hC₀, hV⟩ := barrier_estimate hd hK hU
  let D (s : ℝ≥0) := 1 + (1 + 2 * C₀) * s
  refine ⟨D t, fun ε hε => ?_⟩
  let V (z : State n m) := U (coords z.1)
  have hV₀ (z : State n m) : 0 ≤ ε * V z :=
    mul_nonneg hε.le (zero_le_one.trans (hU.one_le _))
  let u (s : ℝ≥0) (z : State n m) := ∫ w, φ w ∂K s z
  let p (s : ℝ≥0) (z : State n m) := u s z - ε * V z
  let q (s : ℝ≥0) (z : State n m) := -u s z - ε * V z
  have hu (s : ℝ≥0) (z : State n m) : |u s z| ≤ ‖φ‖ := by
    have := hK.markov s
    simpa [u, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := K s z)
      (f := ⇑φ) (Eventually.of_forall φ.norm_coe_le_norm)
  have hp (s : ℝ≥0) (z : State n m) : p s z ≤ ‖φ‖ :=
    (sub_le_self _ (hV₀ z)).trans ((le_abs_self _).trans (hu s z))
  have hq (s : ℝ≥0) (z : State n m) : q s z ≤ ‖φ‖ :=
    (sub_le_self _ (hV₀ z)).trans ((neg_le_abs _).trans (hu s z))
  obtain ⟨r, hr⟩ := hU.proper (2 * ‖φ‖ / ε)
  let M := coords (n := n) ⁻¹' Metric.closedBall 0 r
  have hM : IsCompact M := isClosedEmbedding_coords.isCompact_preimage (isCompact_closedBall _ _)
  have hout (z : State n m) (hz : z.1 ∉ M) : 2 * ‖φ‖ ≤ ε * V z := by
    apply ((div_lt_iff₀' hε).mp (hr z.1 ?_)).le
    exact le_of_not_ge fun h => hz (by simpa [M] using h)
  obtain ⟨A₀, hA₀, hinit⟩ := modulus hM (f := fun k x => φ (x, k))
    (fun k => φ.continuous.comp (continuous_id.prodMk continuous_const)) hε
  obtain ⟨C, hC, hstep⟩ := step hd hK hM (norm_nonneg φ) hε
  let A (s : ℝ≥0) := A₀ * Real.exp (C * s)
  let B (s : ℝ≥0) := ε * D s
  have hA (s : ℝ≥0) : 1 ≤ A s := one_le_mul_of_one_le_of_one_le hA₀ (Real.one_le_exp
    (mul_nonneg hC s.coe_nonneg))
  have hB (s : ℝ≥0) : 0 ≤ B s := by unfold B D; positivity
  have localize (s : ℝ≥0)
      (hin : ∀ x ∈ M, ∀ y ∈ M, ∀ k, p s (x, k) + q s (y, k) ≤ A s * gap x y + B s) :
      Paired (p s) (q s) (A s) (B s) := by
    rintro ⟨x, k⟩ ⟨y, l⟩ (e : k = l)
    subst l
    by_cases h : x ∈ M ∧ y ∈ M
    · exact hin x h.1 y h.2 k
    have hz := add_nonneg (mul_nonneg (zero_le_one.trans (hA s)) (gap_nn x y)) (hB s)
    apply le_trans _ hz
    rcases not_and_or.mp h with hx | hy
    · unfold p
      linarith only [(abs_le.mp (hu s (x, k))).2, hq s (y, k), hout (x, k) hx]
    · unfold q
      linarith only [(abs_le.mp (hu s (y, k))).1, hp s (x, k), hout (y, k) hy]
  have base : Paired (p 0) (q 0) (A 0) (B 0) := by
    refine localize 0 fun x hx y hy k => ?_
    have hi : |φ (x, k) - φ (y, k)| ≤ A₀ * gap x y + ε := (hinit k x hx).2 y hy
    simp only [p, q, u, hK.zero, Kernel.id_apply, integral_dirac, A, B, D, NNReal.coe_zero,
      mul_zero, Real.exp_zero, add_zero, mul_one]
    linarith only [(abs_le.mp hi).2, hV₀ (x, k), hV₀ (y, k)]
  obtain ⟨h₀, hh₀, hstep'⟩ := hstep (A t) (hA t)
  have bound : Paired (p t) (q t) (A t) (B t) := by
    refine subdivide (P := fun s => Paired (p s) (q s) (A s) (B s)) hh₀ base ?_
    intro h hh hh' s hs hpair
    have hAt : A s ≤ A t := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hC))
      (zero_le_one.trans hA₀)
    have hAh : A s * (1 + C * h) ≤ A (h + s) := by
      calc
        _ ≤ A s * Real.exp (C * h) := mul_le_mul_of_nonneg_left
          (by rw [add_comm]; exact Real.add_one_le_exp _) (zero_le_one.trans (hA s))
        _ = _ := by unfold A; rw [NNReal.coe_add, mul_add, Real.exp_add]; ring
    have iφ (z : State n m) : Integrable (⇑φ) ((K s ∘ₖ K h) z) := by
      rw [← hK.add]
      have := hK.markov (h + s)
      exact Integrable.of_bound φ.continuous.aestronglyMeasurable _
        (Eventually.of_forall φ.norm_coe_le_norm)
    have iu (z : State n m) : Integrable (u s) (K h z) := (iφ z).integral_comp
    have eu (z : State n m) : u (h + s) z = ∫ w, u s w ∂K h z := by
      unfold u
      rw [hK.add, Kernel.integral_comp (iφ z)]
    have iV (z : State n m) : Integrable (fun w => ε * V w) (K h z) :=
      (hV h z).1.const_mul ε
    refine localize (h + s) fun x hx y hy k => ?_
    have hi := hstep' h hh hh' x hx y hy k (p s) (q s) ((iu _).sub (iV _))
      ((iu _).neg.sub (iV _)) (hp s) (hq s) _ _ (hA s) hAt (hB s) hpair
    unfold p q at hi ⊢
    rw [integral_sub (iu _) (iV _), integral_sub (f := fun w => -u s w) (iu _).neg (iV _),
      integral_neg, integral_const_mul, integral_const_mul] at hi
    rw [eu, eu]
    have hV' (z : State n m) : ε * (∫ w, V w ∂K h z) ≤ ε * (V z + C₀ * h) :=
      mul_le_mul_of_nonneg_left (hV h z).2 hε.le
    have hBh : B (h + s) = B s + ε * h + 2 * ε * C₀ * h := by
      unfold B D
      rw [NNReal.coe_add]
      ring
    linarith only [hi, hV' (x, k), hV' (y, k), hBh,
      mul_le_mul_of_nonneg_right hAh (gap_nn x y)]
  refine ⟨A t, fun x y k => ?_⟩
  have hb := bound (x, k) (y, k) rfl
  simp only [p, q, V, B, u] at hb
  linarith only [hb]

/- Short steps propagate a quadratic modulus, up to an arbitrarily small error
and a Lyapunov barrier. No continuity of the intervening payoffs is needed. -/
theorem feller (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) : Feller K := by
  intro t φ
  obtain ⟨D, hD⟩ := envelope hd hK hU t φ
  refine continuous_prod_of_discrete_right.mpr fun k =>
    continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε (D + U (coords x) + U (coords x))
  obtain ⟨A, hA⟩ := hD δ hδ
  let E (v : (Fin n → ℝ≥0) × (Fin n → ℝ≥0)) :=
    A * gap v.1 v.2 + δ * (D + U (coords v.1) + U (coords v.2))
  have hv := continuous_comp_coords hU.smooth
  have hc : Continuous E := (continuous_const.mul continuous_gap).add
    (continuous_const.mul ((continuous_const.add (hv.comp continuous_fst)).add
      (hv.comp continuous_snd)))
  have he : E (x, x) < ε := by simpa [E, gap, mul_comm] using hsmall
  have hn : ∀ᶠ v in 𝓝 (x, x), E v < ε := hc.continuousAt.eventually (gt_mem_nhds he)
  have h₁ : Tendsto (fun y => (y, x)) (𝓝 x) (𝓝 (x, x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₂ : Tendsto (fun y => (x, y)) (𝓝 x) (𝓝 (x, x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h₁.eventually hn, h₂.eventually hn] with y hy hy'
  rw [Real.dist_eq]
  exact abs_sub_lt_iff.mpr ⟨(hA y x k).trans_lt hy, (hA x y k).trans_lt hy'⟩

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
