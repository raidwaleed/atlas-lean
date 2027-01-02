/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BernoulliFactor.Recycle
import Mathlib.MeasureTheory.Measure.Real

/-!
# Independent binary streams

Each site locates a mark by relative position. Two sites using the same mark read disjoint
subsequences there. To compare two finite output patterns, partition the event according to
the first finite set of flips realizing their difference. No conditioning on an infinite
configuration is involved.
-/

namespace MathlibExt.Dynamics.BernoulliFactor

open MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted
open MeasureTheory ProbabilityTheory Finset

variable {G : Type} [Group G] {l k : ℕ}
  {R : Reserve G (Block l k)} {w : (Fin l → Fin 2) → G}
  (A : Allocation R.event (supply R w))

private def lastBit : Block l k → Fin 2
  | none => 1
  | some _ => 0

open Classical in
private noncomputable def vertex (R : Reserve G (Block l k)) (x : Config G) (g : G) : Fin 2 :=
  if view g x ∈ R.event then R.bits x g none else 0

private lemma measurable_vertex (R : Reserve G (Block l k)) : Measurable (vertex R) := by
  classical
  exact Measurable.of_eval fun g => Measurable.ite
    (R.measurable_event.preimage (measurable_view g)) (R.measurable_bits g).eval measurable_const

private lemma vertex_view (R : Reserve G (Block l k)) (x : Config G) (h : G) :
    vertex R (view h x) = view h (vertex R x) := by
  funext g
  change vertex R (view h x) g = vertex R x (h * g)
  classical
  unfold vertex
  apply if_congr (by rw [view_view]) _ rfl
  simp [Reserve.bits, view, mul_assoc]

private noncomputable def flips (R : Reserve G (Block l k)) (M : Finset G) : Config G :=
  ∑ g ∈ M, R.mask g lastBit

/-- For a reserve on a group and an allocation for its supply, if every site of the finite
set `M` is marked in `x`, flipping its last bits preserves all marks and allocated edges
and toggles the vertex labels exactly on `M`. -/
private lemma flip_data {M : Finset G} {x : Config G} (hm : ∀ g ∈ M, view g x ∈ R.event) :
    (∀ g, view g (x + flips R M) ∈ R.event ↔ view g x ∈ R.event) ∧
      A.edge (x + flips R M) = A.edge x ∧
      vertex R (x + flips R M) = vertex R x + changeBits M := by
  classical
  have he : ∀ g, view g (x + flips R M) ∈ R.event ↔ view g x ∈ R.event := by
    induction M using Finset.induction_on with
    | empty => simp [flips]
    | @insert g M hg ih =>
      have hh := ih (fun i hi => hm i (mem_insert_of_mem hi))
      intro i
      rw [flips, sum_insert hg, add_comm (R.mask g _), ← add_assoc]
      exact (R.mask_marks g lastBit ((hh g).mpr (hm _ (mem_insert_self _ _))) i).trans (hh i)
  have hb (g) (hg : view g x ∈ R.event) :
      R.bits (x + flips R M) g = R.bits x g + if g ∈ M then lastBit else 0 := by
    have hs : R.bits (flips R M) g = ∑ a ∈ M, R.bits (R.mask a lastBit) g := by
      funext j
      simp only [flips, Reserve.bits, Finset.sum_apply]
    rw [R.bits_add, hs, sum_eq_ite g (fun a ha hne => R.bits_other (hm a ha) hg hne lastBit),
      R.bits_mask]
  have hf : available R w (x + flips R M) = available R w x := by
    ext e
    simp only [available, Set.mem_ofPred_eq, he]
    refine and_congr_right fun h => ?_
    have ht : test e.2 (if e.1 ∈ M then lastBit (k := k) else 0) = 0 := by
      funext t; simp [test, ite_apply, lastBit]
    simp only [passes, hb _ h, test_add, ht, add_zero]
  refine ⟨he, ?_, ?_⟩
  · apply A.fixed _ _ he
    intro g i; rw [supply_view, supply_view, hf]
  · funext g
    by_cases hg : view g x ∈ R.event
    · by_cases h : g ∈ M <;> simp [vertex, he, hg, hb g hg, changeBits, h, lastBit]
    · have h : g ∉ M := fun h => hg (hm g h)
      simp [vertex, he, hg, changeBits, h]

variable (u : ℕ → G)

private noncomputable def locate (R : Reserve G (Block l k)) (x : Config G) (g : G) : ℕ :=
  first (fun n => view (g * u n) x ∈ R.event)

private noncomputable def request (R : Reserve G (Block l k)) (x : Config G) (a : G × ℕ) : G × ℕ :=
  let j := locate u R x a.1
  (a.1 * u j, Nat.pair j a.2)

private lemma request_injective (R : Reserve G (Block l k)) (x : Config G) :
    Function.Injective (request u R x) := by
  rintro ⟨g, i⟩ ⟨h, j⟩ he
  simp only [request, Prod.mk.injEq, Nat.pair_eq_pair] at he
  rw [he.2.1] at he
  exact Prod.ext (mul_right_cancel he.1) he.2.2

private noncomputable def readout (x z : Config G) (a : G × ℕ) : Fin 2 :=
  let p := request u R x a
  saved A x p.2 z p.1

private lemma measurable_readout [Countable G] {z : Config G → Config G} (hz : Measurable z) :
    Measurable fun x => readout A u x (z x) := by
  apply Measurable.of_eval
  intro a
  have hm : Measurable (fun x => locate u R x a.1) :=
    measurable_first (fun x n => view (a.1 * u n) x ∈ R.event)
      (fun _ => R.measurable_event.preimage (measurable_view _))
  exact measurable_select (i := fun x => locate u R x a.1)
    (fun n => hm (measurableSet_singleton n))
    (f := fun n x => saved A x (Nat.pair n a.2) (z x) (a.1 * u n))
    fun _ => (measurable_saved _ _ hz).eval

private noncomputable def stream (x : Config G) : G × ℕ → Fin 2 := readout A u x (vertex R x)

private lemma stream_view (x : Config G) (h g : G) (n : ℕ) :
    stream A u (view h x) (g, n) = stream A u x (h * g, n) := by
  have hl : locate u R (view h x) g = locate u R x (h * g) := by simp [locate, mul_assoc]
  simp only [stream, readout, request, hl, vertex_view, saved_view]
  simp [view, mul_assoc]

private lemma realize (hu : Function.Surjective u) {x : Config G} (hx : Sound A x)
    (hx' : ∃ g, view g x ∈ R.event) (F : Finset (G × ℕ)) (v : F → Fin 2) :
    ∃ M : Finset G, (∀ g ∈ M, view g x ∈ R.event) ∧
      F.restrict (readout A u x (changeBits M)) = v := by
  classical
  let r (i : F) := request u R x i.val
  have hr : Function.Injective r := (request_injective u R x).comp Subtype.val_injective
  let q := Function.extend r v (0 : G × ℕ → Fin 2)
  let S := univ.image fun i : F => (r i).1
  have hs : ∀ g ∈ S, view g x ∈ R.event := by
    refine forall_mem_image.mpr fun i _ => ?_
    obtain ⟨g, hg⟩ := hx'
    obtain ⟨n, hn⟩ := hu (i.val.1⁻¹ * g)
    exact first_spec (p := fun j => view (i.val.1 * u j) x ∈ R.event) ⟨n, by simpa [hn]⟩
  let N := univ.sup fun i : F => (r i).2
  obtain ⟨M, hm, he⟩ := lift_pattern A hx S hs (N + 1) (fun g n => q (g, n))
  refine ⟨M, hm, funext fun i => ?_⟩
  have hi : (r i).2 < N + 1 := Nat.lt_succ_of_le (le_sup (f := fun j => (r j).2) (mem_univ i))
  exact (he _ (mem_image_of_mem _ (mem_univ i)) _ hi).trans (hr.extend_apply v _ i)

omit [Group G] in
/-- Let the measurable sets `H n` cover almost every binary configuration. If on each `H n`
adding the mask `m n` preserves membership in every `H j` and takes membership in `P` to
membership in `Q` and conversely, the measurable sets `P` and `Q` have equal fair product mass. -/
private lemma equal_by_masks (H : ℕ → Set (Config G)) (m : ℕ → Config G)
    (hH : ∀ n, MeasurableSet (H n)) (hc : ∀ᵐ x ∂twoShiftMeasure G, ∃ n, x ∈ H n)
    {P Q : Set (Config G)} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (he : ∀ n x, x ∈ H n → (∀ j, x + m n ∈ H j ↔ x ∈ H j) ∧ (x ∈ P ↔ x + m n ∈ Q)) :
    twoShiftMeasure G P = twoShiftMeasure G Q := by
  have ht := MeasurableSet.disjointed hH
  have hcover : twoShiftMeasure G (⋃ n, H n)ᶜ = 0 :=
    ae_iff.mp (hc.mono fun _ hx => Set.mem_iUnion.mpr hx)
  have hpart (B : Set (Config G)) (hB : MeasurableSet B) :
      twoShiftMeasure G B = ∑' n, twoShiftMeasure G (B ∩ disjointed H n) := by
    rw [← measure_inter_conull hcover, ← iUnion_disjointed, Set.inter_iUnion]
    exact measure_iUnion (fun i j h => (disjoint_disjointed H h).mono
      Set.inter_subset_right Set.inter_subset_right) (fun n => hB.inter (ht n))
  rw [hpart P hP, hpart Q hQ]
  refine tsum_congr fun n => ?_
  have hshift (x : Config G) (hx : x ∈ disjointed H n) : x + m n ∈ disjointed H n := by
    simpa only [disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      (he n x hx.1).1] using hx
  rw [← (preserving_add (m n)).measure_preimage (hQ.inter (ht n)).nullMeasurableSet]
  congr 1
  ext x
  have hmem : x + m n ∈ disjointed H n ↔ x ∈ disjointed H n := by
    have h0 : m n + m n = 0 := funext fun _ => bit_twice _
    exact ⟨fun hx => by simpa [add_assoc, h0] using hshift _ hx, hshift x⟩
  simp only [Set.mem_preimage, Set.mem_inter_iff, hmem]
  exact and_congr_left fun hx => (he n x hx.1).2

private lemma equal_patterns [Countable G] [Infinite G] (hu : Function.Surjective u)
    (hR : 0 < (twoShiftMeasure G).real R.event) (F : Finset (G × ℕ)) (v z : F → Fin 2) :
    twoShiftMeasure G {x | F.restrict (stream A u x) = v} =
      twoShiftMeasure G {x | F.restrict (stream A u x) = z} := by
  classical
  obtain ⟨m, hm⟩ := exists_surjective_nat (Finset G)
  let H (n : ℕ) := {x | (∀ g ∈ m n, view g x ∈ R.event) ∧
    F.restrict (readout A u x (changeBits (m n))) = z - v}
  have hfiber {b : Config G → Config G} (hb : Measurable b) (a : F → Fin 2) :
      MeasurableSet {x | F.restrict (readout A u x (b x)) = a} :=
    (F.measurable_restrict.comp (measurable_readout A u hb)) (measurableSet_singleton a)
  have hH (n : ℕ) : MeasurableSet (H n) := by
    have h : MeasurableSet {x | ∀ g ∈ m n, view g x ∈ R.event} := by
      simp only [← Set.iInter_ofPred]
      exact MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ =>
        R.measurable_event.preimage (measurable_view g)
    exact h.inter (hfiber (measurable_const (a := changeBits (m n))) (z - v))
  refine equal_by_masks H (fun n => flips R (m n)) hH ?_
    (hfiber (measurable_vertex R) v) (hfiber (measurable_vertex R) z) ?_
  · have hr : twoShiftMeasure G R.event ≠ 0 := fun h => by simp [Measure.real, h] at hR
    filter_upwards [sound_ae A, hit R.measurable_event hr] with x hx hx'
    obtain ⟨M, hM⟩ := realize A u hu hx hx' F (z - v)
    obtain ⟨n, rfl⟩ := hm M
    exact ⟨n, hM⟩
  · intro n x hx
    obtain ⟨hf, hedge, hv⟩ := flip_data A hx.1
    have hread (b) : readout A u (x + flips R (m n)) b = readout A u x b := by
      funext a
      simp only [readout, request, locate, hf, saved_fixed A hedge]
    constructor
    · intro j; simp only [H, Set.mem_ofPred_eq, hf, hread]
    have hs : stream A u (x + flips R (m n)) = stream A u x + readout A u x (changeBits (m n)) := by
      unfold stream
      rw [hread, hv]
      funext a; simp [readout, saved_add]
    simp only [Set.mem_ofPred_eq, hs]
    change F.restrict (stream A u x) = v ↔ F.restrict (stream A u x) +
      F.restrict (readout A u x (changeBits (m n))) = z
    rw [hx.2, ← eq_sub_iff_add_eq, sub_sub_cancel]

/-- Every group coordinate receives its own independent stream of unbiased bits.
The map commutes with translation on all configurations, including the exceptional inputs. -/
public theorem exists_streams [Countable G] (hna : ¬ IsAmenable G) :
    ∃ Y : Config G → Config (G × ℕ), Measurable Y ∧
      (∀ x h g n, Y (view h x) (g, n) = Y x (h * g, n)) ∧
      (twoShiftMeasure G).map Y = twoShiftMeasure (G × ℕ) := by
  classical
  have : Infinite G := ⟨fun hf => hna (isAmenable_of_finite G)⟩
  obtain ⟨l, k, R, w, hR, he⟩ := exists_excess hna
  obtain ⟨A⟩ := exists_allocation R.measurable_event (measurable_supply R w) he
  obtain ⟨u, hu⟩ := exists_surjective_nat G
  have hy : Measurable (stream A u) := measurable_readout A u (measurable_vertex R)
  refine ⟨stream A u, hy, stream_view A u, ?_⟩
  let ν := uniformOn (Set.univ : Set (Fin 2))
  refine ((Measure.isProjectiveLimit_infinitePi (fun _ : G × ℕ => ν)).unique ?_).symm
  intro F
  have hm : Measurable (F.restrict ∘ stream A u) := F.measurable_restrict.comp hy
  rw [Measure.map_map (measurable_restrict _) hy]
  refine Measure.ext_of_singleton fun z => ?_
  rw [Measure.map_apply hm (measurableSet_singleton _), Measure.pi_singleton]
  have hh := uniform_mass (μ := twoShiftMeasure G) MeasurableSet.univ (F.restrict ∘ stream A u)
    (fun a => hm (measurableSet_singleton a)) z (fun a => by
      rw [Set.univ_inter, Set.univ_inter]; exact equal_patterns A u hu hR F a z)
  rw [Set.univ_inter, probReal_univ] at hh
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
    simp [ν, uniformOn_univ])).mp
  change (twoShiftMeasure G).real {x | (F.restrict ∘ stream A u) x = z} = _
  rw [hh]
  simp [ν, uniformOn_univ]

end MathlibExt.Dynamics.BernoulliFactor
