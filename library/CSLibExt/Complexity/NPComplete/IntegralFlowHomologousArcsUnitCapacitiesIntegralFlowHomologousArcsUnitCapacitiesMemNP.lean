/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Unit-capacity integral flow with homologous arcs belongs to NP

`integralFlowHomologousArcsUnitCapacities_mem_NP` uses a certificate listing the arcs carrying
one unit of flow. The verifier checks that the instance is well formed, that the listed arcs are
distinct arcs of the graph, that the two arcs of every homologous pair are both listed or both
unlisted, that as many listed arcs enter as leave every endpoint of a listed arc other than `s`
and `t`, and that the listed arcs into `t` outnumber those out of `t` by at least the requirement.
A vertex on no listed arc carries no flow, so nothing is checked there, even when the binary vertex
count is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities

open IntegralFlowHomologousArcs
  (IntegralFlowHomologousArcsInstance IntegralFlowHomologousArcsFeasible arcs capacity)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

/-- The number of arcs in the list `F` that enter `v`. -/
private abbrev inCount (F : List (ℕ × ℕ)) (v : ℕ) : ℕ := (F.map Prod.snd).count v

/-- The number of arcs in the list `F` that leave `v`. -/
private abbrev outCount (F : List (ℕ × ℕ)) (v : ℕ) : ℕ := (F.map Prod.fst).count v

/-- What the verifier checks for an instance `i` and a list `F` of arcs: `i` is well formed, `F`
consists of distinct arcs of `i`, the two arcs of every homologous pair occur equally often in
`F`, as many arcs of `F` enter as leave every endpoint of an arc of `F` other than the source and
the sink, and the net number of arcs of `F` into the sink is at least the requirement. -/
private def Accept (i : IntegralFlowHomologousArcsInstance) (F : List (ℕ × ℕ)) : Prop :=
  WellFormed i ∧ F.Nodup ∧ (∀ a ∈ F, a ∈ arcs i) ∧
    (∀ h ∈ i.2.2.2.2.2, F.count h.1 = F.count h.2) ∧
    (∀ v ∈ F.map Prod.fst ++ F.map Prod.snd,
      v = i.2.2.1 ∨ v = i.2.2.2.1 ∨ inCount F v = outCount F v) ∧
    i.2.2.2.2.1 + outCount F i.2.2.2.1 ≤ inCount F i.2.2.2.1

private theorem polyRaw_arcs : PolyRaw arcs := by
  unfold arcs
  fun_prop

open Classical in
attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_accept :
    PolyRaw fun z : IntegralFlowHomologousArcsInstance × List (ℕ × ℕ) =>
      decide (Accept z.1 z.2) := by
  simp only [Accept, WellFormed, IntegralFlowHomologousArcs.WellFormed, arcs, inCount, outCount,
    ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and, Bool.decide_or, decide_not,
    ne_eq, List.count_eq_length_filter, beq_eq_decide]
  fun_prop

/-- With unit capacities, the capacity is the indicator of the arcs. -/
private theorem capacity_unit {i : IntegralFlowHomologousArcsInstance}
    (hu : ∀ a ∈ i.2.1, a.2.2 = 1) (u v : ℕ) :
    capacity i u v = if (u, v) ∈ arcs i then 1 else 0 := by
  unfold capacity
  rcases h : i.2.1.find? _ with _ | q
  · refine (ite_eq_right fun hm => ?_).symm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    exact List.find?_eq_none.mp h a ha (decide_eq_true (Prod.mk.inj he))
  · have hp : q.1 = u ∧ q.2.1 = v := by simpa only [decide_eq_true_eq] using List.find?_some h
    have hq := List.mem_of_find?_eq_some h
    have hm : (u, v) ∈ arcs i := List.mem_map.mpr ⟨q, hq, Prod.ext hp.1 hp.2⟩
    exact (hu q hq).trans (ite_eq_left hm).symm

/-- If both endpoints of every arc in `F` are below `n`, then the multiplicities in `F` of the
pairs `(u, v)` with `u < n` add up to `inCount F v`, and those of the pairs `(v, u)` with `u < n`
add up to `outCount F v`. -/
private theorem sum_count {n : ℕ} {F : List (ℕ × ℕ)} (hF : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (v : ℕ) :
    ∑ u : Fin n, F.count (↑u, v) = inCount F v ∧ ∑ u : Fin n, F.count (v, ↑u) = outCount F v := by
  induction F with
  | nil => simp [inCount, outCount]
  | cons a F ih =>
    obtain ⟨⟨h₁, h₂⟩, h⟩ := List.forall_mem_cons.mp hF
    obtain ⟨x, y⟩ := a
    lift x to Fin n using h₁
    lift y to Fin n using h₂
    simp [inCount, outCount, List.count_cons, Finset.sum_add_distrib, ih h, ite_and, Fin.val_inj]

/-- If the verifier accepts some list `F` for `i`, then `i` is well formed and feasible. -/
private theorem sound {i : IntegralFlowHomologousArcsInstance} {F : List (ℕ × ℕ)}
    (h : Accept i F) : WellFormed i ∧ IntegralFlowHomologousArcsFeasible i := by
  obtain ⟨hw, hd, hsub, hhom, hbal, hnet⟩ := h
  have hsum := sum_count fun a ha => ⟨(hw.1.1.2 a (hsub a ha)).1, (hw.1.1.2 a (hsub a ha)).2.1⟩
  refine ⟨hw, hw.1.2.2.1, hw.1.2.2.2.1, fun u v => F.count (↑u, ↑v),
    ⟨fun _ _ => Nat.cast_nonneg _, fun u v => ?_, fun v hvs hvt => ?_⟩,
    fun h hh u v u' v' h₁ h₂ => by simpa only [h₁, h₂] using hhom h hh, ?_⟩
  · beta_reduce
    rw [capacity_unit hw.2, Nat.cast_le]
    split_ifs with ha
    · exact List.nodup_iff_count_le_one.mp hd _
    · exact (List.count_eq_zero.mpr fun h => ha (hsub _ h)).le
  · beta_reduce
    rw [← Nat.cast_sum, ← Nat.cast_sum, (hsum v).1, (hsum v).2, Nat.cast_inj]
    by_cases hv : v.val ∈ F.map Prod.fst ++ F.map Prod.snd
    · exact ((hbal v hv).resolve_left fun h => hvs (Fin.ext h)).resolve_left
        fun h => hvt (Fin.ext h)
    · rw [List.mem_append, not_or] at hv
      rw [inCount, outCount, List.count_eq_zero.mpr hv.1, List.count_eq_zero.mpr hv.2]
  · beta_reduce
    rw [← Nat.cast_sum, ← Nat.cast_sum, (hsum _).1, (hsum _).2, le_sub_iff_add_le]
    exact_mod_cast hnet

/-- If `i` is well formed and feasible, then the verifier accepts some sublist of the arcs of
`i`. -/
private theorem complete {i : IntegralFlowHomologousArcsInstance}
    (hw : WellFormed i) (h : IntegralFlowHomologousArcsFeasible i) :
    ∃ F : List (ℕ × ℕ), Accept i F ∧ F.Sublist (arcs i) := by
  classical
  obtain ⟨hs, ht, f, ⟨-, hcap, hcons⟩, hhom, hnet⟩ := h
  let F := (arcs i).filter fun a => ∃ u v : Fin i.1, (↑u, ↑v) = a ∧ f u v ≠ 0
  have hsub : ∀ a ∈ F, a ∈ arcs i := fun a ha => List.mem_of_mem_filter ha
  have hd : F.Nodup := hw.1.1.1.filter _
  have hr (a) (ha : a ∈ arcs i) : a.1 < i.1 ∧ a.2 < i.1 :=
    ⟨(hw.1.1.2 a ha).1, (hw.1.1.2 a ha).2.1⟩
  have hsum := sum_count fun a ha => hr a (hsub a ha)
  have hf (u v : Fin i.1) : f u v = F.count (↑u, ↑v) := by
    have hc := hcap u v
    simp only [capacity_unit hw.2, Nat.cast_le] at hc
    have hm : ((u : ℕ), (v : ℕ)) ∈ F ↔ (↑u, ↑v) ∈ arcs i ∧ f u v ≠ 0 := by
      simp [F, Fin.val_inj]
    rw [hd.count]
    grind
  simp only [hf, ← Nat.cast_sum, (hsum _).1, (hsum _).2, Nat.cast_inj] at hcons hhom hnet
  refine ⟨F, ⟨hw, hd, hsub, fun h hh => ?_, fun v hv => ?_, ?_⟩, List.filter_sublist⟩
  · obtain ⟨h₁, h₂⟩ := hw.1.2.2.2.2.2 h hh
    exact hhom h hh ⟨_, (hr _ h₁).1⟩ ⟨_, (hr _ h₁).2⟩ ⟨_, (hr _ h₂).1⟩ ⟨_, (hr _ h₂).2⟩ rfl rfl
  · have hv : v < i.1 := by
      simp only [List.mem_append, List.mem_map] at hv
      obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := hv
      · exact (hr a (hsub a ha)).1
      · exact (hr a (hsub a ha)).2
    exact or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ =>
      hcons ⟨v, hv⟩ (fun h => h₁ (congrArg Fin.val h)) fun h => h₂ (congrArg Fin.val h)
  · rw [le_sub_iff_add_le] at hnet
    exact_mod_cast hnet

end Helpers

/-- **INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem integralFlowHomologousArcsUnitCapacities_mem_NP :
    integralFlowHomologousArcsUnitCapacitiesDec ∈ Cslib.Complexity.NP
    := by
  classical
  -- The certificate that `complete` builds is a sublist of the list of arcs, so its encoding is no
  -- longer than that of the list of arcs, which is polynomially bounded in that of the instance.
  obtain ⟨q, hq⟩ := polyRaw_arcs.length_bound
  refine mem_NP_of_polyRaw (α := IntegralFlowHomologousArcsInstance) (β := List (ℕ × ℕ))
    ?_ ?_ ?_ ?_ (P := fun i => WellFormed i ∧ IntegralFlowHomologousArcsFeasible i) (fun x => ?_)
    polyRaw_accept (fun _ _ h => sound (of_decide_eq_true h)) q ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := IntegralFlowHomologousArcsInstance) x <;>
      simp [integralFlowHomologousArcsUnitCapacitiesDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨F, hF, hsub⟩ := complete hw hf
    exact ⟨F, decide_eq_true hF,
      (Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist hsub).trans (hq i)⟩

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities
