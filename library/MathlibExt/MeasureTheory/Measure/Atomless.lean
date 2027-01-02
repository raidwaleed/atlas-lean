/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.TeichmullerTukey
import Mathlib.Tactic.Ring

@[expose] public section

section
open MeasureTheory Set Filter Topology

namespace MeasureTheory

/-!
# Atomless measures

Basic API for atomless measures: restriction to measurable sets, null singletons
(`IsAtomless.nullSingletonClass`), the Sierpinski theorem that every intermediate measure
value is attained, and finitely many disjoint subsets of a prescribed measure
(`isAtomless_exists_disjoint_subsets`).
-/

/-- **Atomless measure.** A measure $\mu$ on a measurable space is atomless when every
measurable set $s$ with $\mu(s) > 0$ contains a measurable subset $t \subseteq s$ with
$0 < \mu(t) < \mu(s)$. -/
def IsAtomless {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∀ s, MeasurableSet s → 0 < μ s → ∃ t, t ⊆ s ∧ MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s


/-- **Restriction of an atomless measure.** The restriction of an atomless measure to a
measurable set is atomless. -/
theorem isAtomless_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Z : Set α} (hZ : MeasurableSet Z) (hA : IsAtomless μ) :
    IsAtomless (μ.restrict Z) := by
  intro s hs hspos
  have hrestr : (μ.restrict Z) s = μ (s ∩ Z) := Measure.restrict_apply hs
  rw [hrestr] at hspos
  have hmeas : MeasurableSet (s ∩ Z) := hs.inter hZ
  obtain ⟨t, hts, htmeas, htpos, htlt⟩ := hA (s ∩ Z) hmeas hspos
  have htrestr : (μ.restrict Z) t = μ t := by
    rw [Measure.restrict_apply htmeas]
    have hsub : t ∩ Z = t :=
      Set.inter_eq_self_of_subset_left (fun x hx => (hts hx).2)
    rw [hsub]
  refine ⟨t, fun x hx => (hts hx).1, htmeas, htrestr.symm ▸ htpos, ?_⟩
  rw [htrestr, hrestr]
  exact htlt

/-- **Atomless measures have null singletons.** If `μ` is atomless and singletons are measurable,
then every singleton is `μ`-null (`NullSingletonClass`): a singleton of positive measure would
contain a measurable subset of strictly smaller positive measure, but its only subsets are `∅`
and itself. -/
theorem IsAtomless.nullSingletonClass {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} (h : IsAtomless μ) : NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  obtain ⟨t, hts, -, htpos, htlt⟩ := h {x} (measurableSet_singleton x) (pos_iff_ne_zero.2 hx)
  rcases Set.subset_singleton_iff_eq.1 hts with rfl | rfl
  · simp at htpos
  · exact lt_irrefl _ htlt

/-- **Small subsets of positive measure.** Let `μ` be a finite atomless measure, `s` a measurable
set with `0 < μ s` and `ε` a nonzero extended nonnegative real. Then `s` has a measurable subset
`u` with `0 < μ u ≤ ε`. -/
private theorem isAtomless_exists_small_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hA : IsAtomless μ)
    {s : Set α} (hs : MeasurableSet s) (hpos : 0 < μ s) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ u, u ⊆ s ∧ MeasurableSet u ∧ 0 < μ u ∧ μ u ≤ ε := by
  have hhalf : ∀ n : ℕ, ∃ u, u ⊆ s ∧ MeasurableSet u ∧ 0 < μ u ∧ μ u ≤ 2⁻¹ ^ n * μ s := by
    intro n
    induction n with
    | zero => exact ⟨s, le_rfl, hs, hpos, by simp⟩
    | succ n ih =>
      obtain ⟨u, hus, hu, hupos, hule⟩ := ih
      obtain ⟨t, htu, ht, htpos, htlt⟩ := hA u hu hupos
      have hstep : μ u / 2 ≤ 2⁻¹ ^ (n + 1) * μ s := by
        rw [pow_succ', mul_assoc, ENNReal.div_eq_inv_mul]
        gcongr
      have hdiff := measure_sdiff htu ht.nullMeasurableSet (measure_ne_top μ t)
      rcases le_total (μ t) (μ u / 2) with h | h
      · exact ⟨t, htu.trans hus, ht, htpos, h.trans hstep⟩
      · refine ⟨u \ t, sdiff_subset.trans hus, hu.diff ht, hdiff ▸ tsub_pos_of_lt htlt,
          le_trans ?_ hstep⟩
        rw [hdiff, tsub_le_iff_right]
        exact (ENNReal.add_halves _).ge.trans (by gcongr)
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt
    (ENNReal.div_pos hε (measure_ne_top μ s)).ne'
  obtain ⟨u, hus, hu, hupos, hule⟩ := hhalf n
  exact ⟨u, hus, hu, hupos, hule.trans (ENNReal.mul_le_of_le_div hn.le)⟩

/-- **Sierpiński's theorem on atomless measures.** Let $\mu$ be a finite atomless measure. For
every measurable set $s$ and every $t \in [0, \infty]$ with $t \le \mu(s)$, there is a measurable
set $u \subseteq s$ with $\mu(u) = t$. -/
theorem isAtomless_exists_subset_measure_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hA : IsAtomless μ)
    {s : Set α} (hs : MeasurableSet s) {t : ENNReal} (ht : t ≤ μ s) :
    ∃ u, u ⊆ s ∧ MeasurableSet u ∧ μ u = t := by
  -- Take a maximal family of disjoint positive-measure pieces of `s` of total measure at most `t`.
  let F : Set (Set (Set α)) := {C | (∀ c ∈ C, c ⊆ s ∧ MeasurableSet c ∧ 0 < μ c) ∧
    C.PairwiseDisjoint id ∧ ∀ D ⊆ C, D.Finite → μ (⋃₀ D) ≤ t}
  have hF : Order.IsOfFiniteCharacter F := by
    refine fun C => ⟨fun h D hD _ => ⟨fun c hc => h.1 c (hD hc), h.2.1.subset hD,
      fun E hE => h.2.2 E (hE.trans hD)⟩, fun h => ⟨fun c hc => ?_, fun c hc d hd => ?_,
      fun D hD hDf => (h D hD hDf).2.2 D le_rfl hDf⟩⟩
    · exact (h {c} (singleton_subset_iff.2 hc) (finite_singleton c)).1 c rfl
    · exact (h {c, d} (pair_subset hc hd) (toFinite _)).2.1 (.inl rfl) (.inr rfl)
  obtain ⟨C, -, hC⟩ := hF.exists_maximal (x := ∅) ⟨by simp, by simp, by simp⟩
  obtain ⟨hCs, hCd, hCt⟩ := hC.prop
  have hcount : C.Countable := by
    have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun c : C => c.1)
      (fun c => (hCs c c.2).2.1) fun c d hcd => hCd c.2 d.2 (Subtype.coe_ne_coe.2 hcd)
    simpa [(hCs _ _).2.2, countable_univ_iff, countable_coe_iff] using h
  have hw : MeasurableSet (⋃₀ C) := .sUnion hcount fun c hc => (hCs c hc).2.1
  have hwt : μ (⋃₀ C) ≤ t := by
    rw [measure_sUnion hcount hCd fun c hc => (hCs c hc).2.1, tsum_eq_iSup_sum]
    refine iSup_le fun D => ?_
    rw [← measure_biUnion_finset (f := fun c : C => c.1)
      (fun c _ d _ hcd => hCd c.2 d.2 (Subtype.coe_ne_coe.2 hcd)) fun c _ => (hCs c c.2).2.1]
    simpa [sUnion_image] using hCt (Subtype.val '' (D : Set C)) (by simp) (D.finite_toSet.image _)
  refine ⟨⋃₀ C, sUnion_subset fun c hc => (hCs c hc).1, hw, hwt.eq_of_not_lt fun hlt => ?_⟩
  -- Otherwise a small piece of the remainder would enlarge the family.
  obtain ⟨v, hvs, hv, hvpos, hvle⟩ := isAtomless_exists_small_subset hA (hs.diff hw)
    ((tsub_pos_of_lt (hlt.trans_le ht)).trans_le le_measure_sdiff) (tsub_pos_of_lt hlt).ne'
  have hvC : ∀ c ∈ C, Disjoint v c := fun c hc =>
    disjoint_left.2 fun x hx hxc => (hvs hx).2 ⟨c, hc, hxc⟩
  have hmem : insert v C ∈ F := by
    refine ⟨forall_mem_insert.2 ⟨⟨hvs.trans sdiff_subset, hv, hvpos⟩, hCs⟩,
      hCd.insert fun c hc _ => hvC c hc, fun D hD _ => ?_⟩
    calc μ (⋃₀ D) ≤ μ (v ∪ ⋃₀ C) := measure_mono (sUnion_insert v C ▸ sUnion_subset_sUnion hD)
      _ ≤ μ v + μ (⋃₀ C) := measure_union_le _ _
      _ ≤ t := add_le_of_le_tsub_right_of_le hwt hvle
  exact hvpos.ne' (by simp [disjoint_self.1 (hvC v (hC.2 hmem (subset_insert v C) (.inl rfl)))])

/-- **Disjoint subsets of prescribed measure.** Let $\mu$ be a finite atomless measure, $s$ a
measurable set, $k \in \mathbb{N}$ and $t \in [0, \infty]$ with $k t \le \mu(s)$. Then $s$
contains $k$ pairwise disjoint measurable sets $u_0, \dots, u_{k-1}$, each of measure
$\mu(u_i) = t$. -/
theorem isAtomless_exists_disjoint_subsets {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (hA : IsAtomless μ) {t : ENNReal} :
    ∀ (k : ℕ) {s : Set α}, MeasurableSet s → (k : ENNReal) * t ≤ μ s →
      ∃ u : Fin k → Set α, (∀ i, u i ⊆ s) ∧ (∀ i, MeasurableSet (u i)) ∧
        (∀ i, μ (u i) = t) ∧ Pairwise (Function.onFun Disjoint u)
  | 0, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | k + 1, s, hs, hk => by
    have ht : t ≤ μ s := le_trans (by
      calc t = 1 * t := (one_mul t).symm
        _ ≤ ((k + 1 : ℕ) : ENNReal) * t := by gcongr; exact_mod_cast Nat.succ_pos k) hk
    obtain ⟨v, hvs, hv, hvt⟩ := isAtomless_exists_subset_measure_eq hA hs ht
    have htop : t ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ s) ht
    have hk' : (k : ENNReal) * t ≤ μ (s \ v) := by
      rw [measure_sdiff hvs hv.nullMeasurableSet (measure_ne_top μ v), hvt]
      refine ENNReal.le_sub_of_add_le_right htop (le_trans (le_of_eq ?_) hk)
      push_cast
      ring
    obtain ⟨u, hus, hum, hut, hud⟩ := isAtomless_exists_disjoint_subsets hA k (hs.diff hv) hk'
    refine ⟨Fin.cons v u, Fin.forall_fin_succ.2 ⟨hvs, fun i => (hus i).trans Set.sdiff_subset⟩,
      Fin.forall_fin_succ.2 ⟨hv, hum⟩, Fin.forall_fin_succ.2 ⟨hvt, hut⟩,
      pairwise_fin_succ_iff.2 ⟨fun i => disjoint_sdiff_left.mono_left (hus i),
        fun i => disjoint_sdiff_right.mono_right (hus i), hud⟩⟩

end MeasureTheory
end
