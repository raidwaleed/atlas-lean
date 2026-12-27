/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.ChordIntegration
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Simultaneous time comparison for spatial test integrals

A countable closed cover gives bounds for the negative rates and chord drops of
each test on each level. The drop bound may use endpoint comparisons for the entire
family. Applying Baire to the common exceptional set enables this use without assuming
the conclusion for any of the tests.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {a b : ℝ} {ι : Type*}

-- Continuous induction from an interior point, then closure at the left endpoint.
private lemma compare_gap {F : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn F (Icc a b))
    (hloc : ∀ x ∈ Ioo a b, ∃ U ∈ 𝓝 x, MonotoneOn F (U ∩ Icc a b)) :
    F a ≤ F b := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  have hc : IsClosed {x | x ∈ Icc a b ∧ F x ≤ F b} :=
    isClosed_Icc.isClosed_le hf continuousOn_const
  suffices hsub : Ioc a b ⊆ {x | x ∈ Icc a b ∧ F x ≤ F b} by
    have hs := closure_minimal hsub hc
    rw [closure_Ioc h.ne] at hs
    exact (hs (left_mem_Icc.mpr hab)).2
  intro u hu
  refine ⟨Ioc_subset_Icc_self hu, ?_⟩
  have hs : IsClosed ({x | F u ≤ F x} ∩ Icc u b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le continuousOn_const
      (hf.mono (Icc_subset_Icc_left hu.1.le))
  refine hs.mem_of_ge_of_forall_exists_gt (show F u ≤ F u from le_rfl) hu.2 ?_
  rintro x ⟨hux, hxu, hxb⟩
  have hax := hu.1.trans_le hxu
  obtain ⟨U, hU, hm⟩ := hloc x ⟨hax, hxb⟩
  obtain ⟨y, hy, hyU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds hU)
  obtain ⟨z, hxz, hz⟩ := exists_between (lt_min (show x < y from hy) hxb)
  obtain ⟨hzy, hzb⟩ := lt_min_iff.mp hz
  exact ⟨z, le_trans (show F u ≤ F x from hux)
    (hm ⟨mem_of_mem_nhds hU, hax.le, hxb.le⟩ ⟨hyU ⟨hxz, hzy⟩,
      (hax.trans hxz).le, hzb.le⟩ hxz.le), hxz, hzb.le⟩

private lemma family_mono {F : ι → ℝ → ℝ} {L : ℕ → Set ℝ}
    (hF : ∀ i, ContinuousOn (F i) (Icc a b))
    (hL : ∀ n, IsClosed (L n)) (hcover : ∀ t ∈ Icc a b, ∃ n, t ∈ L n)
    (hpatch : ∀ n, ∀ K : Set ℝ, IsCompact K → K ⊆ L n →
      ∀ p q, K ⊆ Icc p q → Icc p q ⊆ Icc a b → p ∈ K → q ∈ K →
      (∀ u ∈ K, ∀ v ∈ K, u < v → (∀ z ∈ K, z ≤ u ∨ v ≤ z) →
        ∀ i, F i u ≤ F i v) → ∀ i, F i p ≤ F i q) :
    ∀ i, MonotoneOn (F i) (Icc a b) := by
  let G := {x | ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ i, MonotoneOn (F i) (U ∩ Icc a b)}
  have hG : IsOpen G := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨U, hu, hx, h⟩
    exact ⟨U, fun y hy ↦ ⟨U, hu, hy, h⟩, hu, hx⟩
  let E := Icc a b ∩ Gᶜ
  have hE : IsCompact E := isCompact_Icc.inter_right hG.isClosed_compl
  have gap (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v)
      (he : ∀ z ∈ E, z ≤ u ∨ v ≤ z) (i : ι) : F i u ≤ F i v := by
    apply compare_gap huv ((hF i).mono (Icc_subset_Icc hu hv))
    intro z hz
    have hzG : z ∈ G := by
      by_contra h
      exact (he z ⟨⟨hu.trans hz.1.le, hz.2.le.trans hv⟩, h⟩).elim
        (not_le.mpr hz.1) (not_le.mpr hz.2)
    obtain ⟨U, ho, hzu, hm⟩ := hzG
    exact ⟨U, ho.mem_nhds hzu, (hm i).mono
      (inter_subset_inter_right _ (Icc_subset_Icc hu hv))⟩
  by_cases hn : E.Nonempty
  · have : CompactSpace E := isCompact_iff_compactSpace.mp hE
    have : Nonempty E := hn.to_subtype
    let S (n : ℕ) := (Subtype.val : E → ℝ) ⁻¹' L n
    have hs : ∀ n, IsClosed (S n) := fun n ↦ (hL n).preimage continuous_subtype_val
    have hc : ⋃ n, S n = univ :=
      eq_univ_of_forall fun x ↦ mem_iUnion.mpr (hcover x x.property.1)
    obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hs hc
    obtain ⟨U, hu, heq⟩ := isOpen_induced_iff.mp
      (show IsOpen (interior (S n)) from isOpen_interior)
    rw [← heq] at hx
    obtain ⟨l, r, hxI, hIU⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hu.mem_nhds (show x.val ∈ U from hx))
    have hEL : ∀ z ∈ E, z ∈ Ioo l r → z ∈ L n := by
      intro z hz hzi
      have hz' : (⟨z, hz⟩ : E) ∈ interior (S n) := by rw [← heq]; exact hIU hzi
      exact interior_subset (s := S n) hz'
    exfalso
    refine x.property.2 ⟨Ioo l r, isOpen_Ioo, hxI, ?_⟩
    rintro i u ⟨hui, hau, -⟩ v ⟨hvi, -, hvb⟩ huv
    by_cases hne : (E ∩ Icc u v).Nonempty
    · obtain ⟨p, hp⟩ := (hE.inter_right isClosed_Icc).exists_isLeast hne
      obtain ⟨q, hq⟩ := (hE.inter_right isClosed_Icc).exists_isGreatest hne
      have hpq := hp.2 hq.1
      have hup := hp.1.2.1
      have hqv := hq.1.2.2
      have hap := hau.trans hup
      have hqb := hqv.trans hvb
      refine (gap u p hau (hpq.trans hqb) hup (fun z hz ↦ ?_) i).trans ?_
      · exact or_iff_not_imp_left.mpr fun h ↦ le_of_not_gt fun k ↦
          k.not_ge (hp.2 ⟨hz, (not_le.mp h).le, k.le.trans (hpq.trans hqv)⟩)
      refine le_trans ?_ (gap q v (hap.trans hpq) hvb hqv (fun z hz ↦ ?_) i)
      · refine hpatch n (E ∩ Icc p q) (hE.inter_right isClosed_Icc) ?_ p q inter_subset_right
          (Icc_subset_Icc hap hqb) ⟨hp.1.1, le_rfl, hpq⟩ ⟨hq.1.1, hpq, le_rfl⟩ ?_ i
        · exact fun z hz ↦ hEL z hz.1 ⟨hui.1.trans_le (hup.trans hz.2.1),
            (hz.2.2.trans hqv).trans_lt hvi.2⟩
        · intro s hs t ht hst h
          refine gap s t (hap.trans hs.2.1) (ht.2.2.trans hqb) hst.le ?_
          intro z hz
          rcases le_or_gt z s with e | e
          · exact Or.inl e
          rcases le_or_gt t z with k | k
          · exact Or.inr k
          exact h z ⟨hz, hs.2.1.trans e.le, k.le.trans ht.2.2⟩
      · exact or_iff_not_imp_right.mpr fun h ↦ le_of_not_gt fun k ↦
          k.not_ge (hq.2 ⟨hz, (hup.trans hpq).trans k.le, (not_le.mp h).le⟩)
    exact gap u v hau hvb huv (fun z hz ↦ by
      by_contra! h
      exact hne ⟨z, hz, h.1.le, h.2.le⟩) i
  exact fun i _ hu _ hv huv ↦ gap _ _ hu.1 hv.2 huv (fun z hz ↦ (hn ⟨z, hz⟩).elim) i

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Simultaneous comparison for a family of separately continuous test densities on
`[a,b]` and a finite measure space with second countable metrizable topology and
measurable opens. At every time each test is bounded almost everywhere by a fixed
integrable spatial majorant for that test. On each level of a countable closed cover
and for each test there is a nonnegative constant `C` such that

* at interior times on the level, the pointwise right derivative is continuous and
  integrable in space, its integral is nonnegative, and its negative part has integral
  at most `C`,
* between two times on the level, if all test integrals are ordered at those endpoints,
  then the integral of the positive part of the drop is at most `C` times the elapsed time.

Then all the test integrals are nondecreasing on the whole interval. -/
public theorem test_integrals_monotone {f : ι → ℝ → X → ℝ} {L : ℕ → Set ℝ}
    (hL : ∀ n, IsClosed (L n)) (hcover : ∀ t ∈ Icc a b, ∃ n, t ∈ L n)
    (htime : ∀ i x, ContinuousOn (fun t ↦ f i t x) (Icc a b))
    (hspace : ∀ i, ∀ t ∈ Icc a b, Continuous (f i t))
    (hbound : ∀ i, ∃ B : X → ℝ, Integrable B μ ∧
      ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, ‖f i t x‖ ≤ B x)
    (hlevel : ∀ n i, ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ L n, t ∈ Ioo a b → ∃ d : X → ℝ,
        (∀ x, HasDerivWithinAt (fun s ↦ f i s x) (d x) (Ioi t) t) ∧
        Continuous d ∧ Integrable d μ ∧ (0 ≤ ∫ x, d x ∂μ) ∧ (∫ x, max (-d x) 0 ∂μ) ≤ C) ∧
      (∀ u ∈ L n, ∀ v ∈ L n, u ∈ Icc a b → v ∈ Icc a b → u < v →
        (∀ j, (∫ x, f j u x ∂μ) ≤ ∫ x, f j v x ∂μ) →
        (∫ x, max (f i u x - f i v x) 0 ∂μ) ≤ C * (v - u))) :
    ∀ i, MonotoneOn (fun t ↦ ∫ x, f i t x ∂μ) (Icc a b) := by
  refine family_mono ?_ hL hcover ?_
  · intro i
    obtain ⟨B, hi, h⟩ := hbound i
    exact continuousOn_of_dominated (fun t ht ↦ (hspace i t ht).aestronglyMeasurable)
      h hi (Eventually.of_forall (htime i))
  intro n K hk hl p q hsub hpq hp hq hg i
  obtain ⟨C, hc, hd, hdrop⟩ := hlevel n i
  obtain ⟨B, hi, h⟩ := hbound i
  have sub := hsub.trans hpq
  refine integral_le_of_chords (f := f i) hk hsub hp hq hc
    (fun x ↦ (htime i x).mono sub) (fun t ht ↦ hspace i t (sub ht))
    (fun t ht ↦ hi.mono' (hspace i t (sub ht)).aestronglyMeasurable (h t (sub ht))) ?_ ?_
  · exact fun t ht ht' ↦ hd t (hl ht)
      ⟨(sub hp).1.trans_lt ht'.1, ht'.2.trans_le (sub hq).2⟩
  · intro u hu v hv huv hgap
    have hinc := hg u hu v hv huv hgap
    exact ⟨hinc i, hdrop u (hl hu) v (hl hv) (sub hu) (sub hv) huv hinc⟩

end FluxLimitedChemotaxis
