/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOneDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM EDGE-COST FLOW with capacities 2 and prices 0/1 belongs to NP

The certificate lists the arcs that carry flow, each repeated once per unit of its flow. The
verifier is a Boolean check on the decoded instance and certificate, and `mem_NP_of_polyRaw` turns
it into a verifier on bit strings. It tests conservation only at endpoints of listed arcs and never
enumerates the vertices, since their count is written in binary.

A yes-instance has an accepted certificate of encoded length at most `2 * N * (2 * N + 1)`, where
`N` is the length of the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open MinimumEdgeCostFlow
  (MinimumEdgeCostFlowInstance arcs capacity price MinimumEdgeCostFlowFeasible)

private abbrev Input := MinimumEdgeCostFlowInstance
private abbrev Cert := List (ℕ × ℕ)

-- The numbers of listed arcs into `v` and out of `v`, counted with repetition.
private def inflow (C : Cert) (v : ℕ) : ℕ := (C.map Prod.snd).count v
private def outflow (C : Cert) (v : ℕ) : ℕ := (C.map Prod.fst).count v

-- The total price of the arcs listed at least once, each counted once.
private def cost (i : Input) (C : Cert) : ℕ :=
  (i.2.1.map fun a => if (a.1, a.2.1) ∈ C then a.2.2.2 else 0).sum

private def check (i : Input) (C : Cert) : Prop :=
  WellFormed i ∧ (∀ e ∈ C, e ∈ arcs i ∧ C.count e ≤ 2) ∧
    (∀ v ∈ C.map Prod.fst ++ C.map Prod.snd,
      v ≠ i.2.2.1 → v ≠ i.2.2.2.1 → inflow C v = outflow C v) ∧
    i.2.2.2.2.1 + outflow C i.2.2.2.1 ≤ inflow C i.2.2.2.1 ∧ cost i C ≤ i.2.2.2.2.2

private instance decidableCheck (i : Input) (C : Cert) : Decidable (check i C) := by
  unfold check WellFormed MinimumEdgeCostFlow.WellFormed
  infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw fun z : Input × Cert => decide (check z.1 z.2) := by
  simp only [check, WellFormed, MinimumEdgeCostFlow.WellFormed, arcs, inflow, outflow, cost,
    ← List.dedup_eq_self, List.count, List.countP_eq_length_filter, beq_eq_decide, ne_eq,
    ↓List.decide_forall_mem, Bool.decide_and, Bool.decide_or, decide_implies, decide_not,
    dite_eq_ite, ite_not]
  fun_prop

/-! ### The multiplicities of a certificate form a flow -/

-- The induction follows `totals` in `DirectedTwoCommodityIntegralFlowMemNP`.
private theorem sum_count {n : ℕ} {C : Cert} (hC : ∀ e ∈ C, e.1 < n ∧ e.2 < n) (v : ℕ) :
    ∑ u : Fin n, C.count (u.val, v) = inflow C v ∧
      ∑ u : Fin n, C.count (v, u.val) = outflow C v := by
  induction C with
  | nil => simp [inflow, outflow]
  | cons e C ih =>
    obtain ⟨hu, hv⟩ := hC e List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := ih fun d hd => hC d (List.mem_cons_of_mem _ hd)
    have k₁ (u : Fin n) : e = (u.val, v) ↔ (⟨e.1, hu⟩ : Fin n) = u ∧ e.2 = v := by
      simp [Prod.ext_iff, Fin.ext_iff]
    have k₂ (u : Fin n) : e = (v, u.val) ↔ (⟨e.2, hv⟩ : Fin n) = u ∧ e.1 = v := by
      simp [Prod.ext_iff, Fin.ext_iff, and_comm]
    simp only [inflow, outflow] at h₁ h₂ ⊢
    simp [List.count_cons, Finset.sum_add_distrib, h₁, h₂, k₁, k₂, ite_and]

-- Adapted from `inputRow` in `MinimumEdgeCostFlowMemNP`.
private theorem lookup {i : Input} (hi : WellFormed i) {a : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ i.2.1) :
    capacity i a.1 a.2.1 = 2 ∧ price i a.1 a.2.1 = a.2.2.2 := by
  unfold capacity price
  cases h : i.2.1.find? (fun b => decide (b.1 = a.1 ∧ b.2.1 = a.2.1)) with
  | none => exact absurd (List.find?_eq_none.mp h a ha) (by simp)
  | some b =>
    have hk := List.find?_some h
    simp only [decide_eq_true_eq] at hk
    obtain rfl := List.inj_on_of_nodup_map hi.1.1.1 (List.mem_of_find?_eq_some h) ha
      (Prod.ext hk.1 hk.2)
    exact ⟨(hi.2 b ha).1, rfl⟩

private theorem capacity_eq {i : Input} (hi : WellFormed i) (e : ℕ × ℕ) :
    capacity i e.1 e.2 = if e ∈ arcs i then 2 else 0 := by
  split
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ‹_›
    exact (lookup hi ha).1
  · rw [capacity, List.find?_eq_none.mpr fun a ha hk => ‹e ∉ arcs i› (List.mem_map.mpr
      ⟨a, ha, Prod.ext (of_decide_eq_true hk).1 (of_decide_eq_true hk).2⟩)]
    rfl

private theorem cost_eq {i : Input} {C : Cert} (hi : WellFormed i) (hC : ∀ e ∈ C, e ∈ arcs i) :
    cost i C = ∑ u : Fin i.1, ∑ v : Fin i.1,
      if C.count (u.val, v.val) = 0 then 0 else price i u v := by
  have key := hi.1.1.1
  rw [cost, ← List.sum_toFinset _ key.of_map, Finset.sum_of_injOn (fun a => (a.1, a.2.1))
    (t := .range i.1 ×ˢ .range i.1) (g := fun e => if e ∈ C then price i e.1 e.2 else 0)]
  · simp [Finset.sum_product, Finset.sum_range, List.count_eq_zero, ite_not]
  · intro a ha b hb h
    exact List.inj_on_of_nodup_map key (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) h
  · intro a ha
    have h := hi.1.1.2 _ (List.mem_map_of_mem (List.mem_toFinset.mp ha))
    simpa using And.intro h.1 h.2.1
  · intro e _ he
    refine ite_eq_right fun h => he ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hC e h)
    exact ⟨a, List.mem_toFinset.mpr ha, rfl⟩
  · intro a ha
    simp only [(lookup hi (List.mem_toFinset.mp ha)).2]

private theorem check_iff {i : Input} {C : Cert} (hi : WellFormed i) (hC : ∀ e ∈ C, e ∈ arcs i)
    (hs : i.2.2.1 < i.1) (ht : i.2.2.2.1 < i.1) (f : Fin i.1 → Fin i.1 → ℕ)
    (hf : ∀ u v, f u v = C.count (u.val, v.val)) :
    check i C ↔
      IsFeasibleFlow (fun u v : Fin i.1 => (capacity i u v : ℝ)) ⟨i.2.2.1, hs⟩ ⟨i.2.2.2.1, ht⟩
        (fun u v => (f u v : ℝ)) ∧
      (i.2.2.2.2.1 : ℝ) ≤ (∑ u, (f u ⟨i.2.2.2.1, ht⟩ : ℝ)) - ∑ w, (f ⟨i.2.2.2.1, ht⟩ w : ℝ) ∧
      (∑ u, ∑ v, if f u v = 0 then 0 else price i u v) ≤ i.2.2.2.2.2 := by
  have hv (e) (he : e ∈ C) : e.1 < i.1 ∧ e.2 < i.1 :=
    (hi.1.1.2 e (hC e he)).imp_right And.left
  have caps : (∀ e ∈ C, e ∈ arcs i ∧ C.count e ≤ 2) ↔
      ∀ u v : Fin i.1, C.count (u.val, v.val) ≤ capacity i u v := by
    constructor
    · intro h u v
      rw [capacity_eq hi (u.val, v.val)]
      by_cases hm : (u.val, v.val) ∈ C
      · simpa [hC _ hm] using (h _ hm).2
      · simp [List.count_eq_zero.mpr hm]
    · intro h e he
      refine ⟨hC e he, ?_⟩
      simpa [capacity_eq hi e, hC e he] using h ⟨e.1, (hv e he).1⟩ ⟨e.2, (hv e he).2⟩
  have flows : (∀ v ∈ C.map Prod.fst ++ C.map Prod.snd,
      v ≠ i.2.2.1 → v ≠ i.2.2.2.1 → inflow C v = outflow C v) ↔
      ∀ v : Fin i.1, v.val ≠ i.2.2.1 → v.val ≠ i.2.2.2.1 → inflow C v = outflow C v := by
    constructor
    · intro h v
      by_cases hm : v.val ∈ C.map Prod.fst ++ C.map Prod.snd
      · exact h v hm
      · rw [List.mem_append, not_or] at hm
        intro _ _
        rw [inflow, outflow, List.count_eq_zero.mpr hm.1, List.count_eq_zero.mpr hm.2]
    · intro h v hm
      refine h ⟨v, ?_⟩
      rcases List.mem_append.mp hm with hm | hm <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      · exact (hv e he).1
      · exact (hv e he).2
  simp only [check, caps, flows, IsFeasibleFlow, hf, hi, true_and, Nat.cast_nonneg, Nat.cast_le,
    implies_true, le_sub_iff_add_le, ← Nat.cast_sum, ← Nat.cast_add, Nat.cast_inj,
    fun v => (sum_count hv v).1, fun v => (sum_count hv v).2, ← cost_eq hi hC, ne_eq, Fin.ext_iff,
    and_assoc]

private theorem complete {i : Input} (hi : WellFormed i) (h : MinimumEdgeCostFlowFeasible i) :
    ∃ C, check i C := by
  obtain ⟨hs, ht, f, hf⟩ := h
  let g (e : ℕ × ℕ) : ℕ := if h : e.1 < i.1 ∧ e.2 < i.1 then f ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ else 0
  refine ⟨(arcs i).flatMap fun e => List.replicate (g e) e,
    (check_iff hi (fun e he => ?_) hs ht f fun u v => ?_).mpr hf⟩
  · obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp he
    exact (List.mem_replicate.mp he).2 ▸ hd
  · have hg : g (u.val, v.val) = f u v := by simp [g]
    have hcap : f u v ≤ capacity i u v := Nat.cast_le.mp (hf.1.2.1 u v)
    rw [capacity_eq hi (u.val, v.val)] at hcap
    rw [List.count_flatMap, List.sum_map_eq_nsmul_single (u.val, v.val) _ fun e he _ => by
      simp [List.count_replicate, he], hi.1.1.1.count]
    split_ifs at hcap ⊢ <;> simp_all

/-! ### Certificate length and membership -/

private theorem length_cert {i : Input} {C : Cert} (h : check i C) :
    (bitEncode C).length ≤ 2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hs : C.Subperm (arcs i ++ arcs i) := List.subperm_ext_iff.mpr fun e he => by
    have hc := List.count_pos_iff.mpr (h.2.1 e he).1
    have := (h.2.1 e he).2
    rw [List.count_append]
    omega
  have harcs : (bitEncode i.2.1).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine (PolyRaw.length_encode_list_le C (bitEncode i).length fun e he => ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h.2.1 e he).1
    have := PolyRaw.length_encode_mem_le ha
    simp only [PolyRaw.length_encode_prod] at this harcs ⊢
    omega
  · have := hs.length_le
    have := PolyRaw.length_le_encode_list i.2.1
    simp only [arcs, List.length_append, List.length_map] at *
    omega

/-- **MINIMUM EDGE-COST FLOW belongs to NP with capacities `2` and prices `0`/`1`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumEdgeCostFlowTwoZeroOne_mem_NP :
    minimumEdgeCostFlowTwoZeroOneDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have c₄ := polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have d₄ := polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumEdgeCostFlowFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list c₄) c₄))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list d₄) d₄))
    (polyCanonical_list (polyCanonical_prod cn cn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) polyCheck (fun i C h => ?_) (2 * Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold minimumEdgeCostFlowTwoZeroOneDec
    cases bitDecode (α := Input) x <;> simp
  · have hc := of_decide_eq_true h
    have hi := hc.1
    exact ⟨hi, hi.1.2.2.1, hi.1.2.2.2.1, _, (check_iff hi (fun e he => (hc.2.1 e he).1) _ _ _
      fun _ _ => rfl).mp hc⟩
  · rintro i ⟨hi, hf⟩
    obtain ⟨C, h⟩ := complete hi hf
    exact ⟨C, decide_eq_true h, by simpa using length_cert h⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne
