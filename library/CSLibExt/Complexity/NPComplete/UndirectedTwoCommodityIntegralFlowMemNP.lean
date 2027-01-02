/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP

The witness lists `(u, v, amount)` records for each commodity. The verifier checks that
the instance is well formed and sums all records for each edge across both commodities
and both orientations to check joint capacity. For each commodity it checks edge support,
net inflow at the sink and conservation at listed endpoints other than the source and sink,
without enumerating all vertices.

For a well-formed instance with feasible integral flows satisfying the joint capacities,
`complete` constructs an accepted witness with one record per orientation of each edge
for each commodity. Each such record takes no more bits than the input edge: reversing
the endpoints preserves their total encoded length, and the amount is at most the capacity.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Records := List Triple
private abbrev Input := UndirectedTwoCommodityIntegralFlowInstance
private abbrev Cert := Records × Records

/-! ### The checks on records -/

private def key (e : Triple) := (e.1, e.2.1)

private def amount (L : Records) (u v : ℕ) :=
  (L.map fun e => if e.1 = u ∧ e.2.1 = v then e.2.2 else 0).sum

private def incoming (L : Records) (v : ℕ) :=
  (L.map fun e => if e.2.1 = v then e.2.2 else 0).sum

private def outgoing (L : Records) (u : ℕ) :=
  (L.map fun e => if e.1 = u then e.2.2 else 0).sum

private def Joins (e : Triple) (u v : ℕ) : Prop :=
  (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)

private def Supported (E L : Records) : Prop :=
  ∀ a ∈ L, ∃ e ∈ E, Joins e a.1 a.2.1

private def VertexBalanced (st : Triple) (L : Records) (v : ℕ) : Prop :=
  v = st.1 ∨ v = st.2.1 ∨ incoming L v = outgoing L v

private def Valid (E : Records) (st : Triple) (L : Records) : Prop :=
  Supported E L ∧ st.2.2 + outgoing L st.2.1 ≤ incoming L st.2.1 ∧
    ∀ a ∈ L, VertexBalanced st L a.1 ∧ VertexBalanced st L a.2.1

private def load (C : Cert) (u v : ℕ) :=
  amount C.1 u v + amount C.1 v u + amount C.2 u v + amount C.2 v u

private def Accepts (i : Input) (C : Cert) : Prop :=
  WellFormed i ∧ (∀ e ∈ i.2.1, load C e.1 e.2.1 ≤ e.2.2) ∧
    Valid i.2.1 i.2.2.1 C.1 ∧ Valid i.2.1 i.2.2.2 C.2

local instance instDecidableAccepts (i : Input) (C : Cert) : Decidable (Accepts i C) := by
  unfold Accepts WellFormed Valid Supported Joins VertexBalanced
  infer_instance

private def check (z : Input × Cert) : Bool := decide (Accepts z.1 z.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check Accepts WellFormed Valid Supported Joins VertexBalanced
  simp only [endpoints, load, amount, incoming, outgoing, ← List.dedup_eq_self, ne_eq,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-! ### From sparse records to flows -/

private def Hits (i : Input) (u v : ℕ) : Prop := ∃ e ∈ i.2.1, Joins e u v

variable {i : Input} {x y : ℕ} {es : Records}

private theorem edgeInfo (hw : WellFormed i) {e : Triple} (he : e ∈ i.2.1) :
    e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ endpoints i :=
  hw.1.2 (key e) (List.mem_map.mpr ⟨e, he, rfl⟩)

private theorem Hits.bounds (hh : Hits i x y) (hw : WellFormed i) : x < i.1 ∧ y < i.1 ∧ x ≠ y := by
  obtain ⟨e, he, h⟩ := hh
  obtain ⟨hu, hv, hn, -⟩ := edgeInfo hw he
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv, hn⟩
  · exact ⟨hv, hu, hn.symm⟩

private theorem hits_iff : Hits i x y ↔ (x, y) ∈ endpoints i ∨ (y, x) ∈ endpoints i := by
  simp only [Hits, Joins, endpoints, List.mem_map, Prod.mk.injEq, and_or_left, exists_or]

private theorem adj_iff_hits (hw : WellFormed i) (a b : Fin i.1) :
    (Graph i).Adj a b ↔ Hits i a b := by
  change (a ≠ b ∧ ((a.val, b.val) ∈ endpoints i ∨ (b.val, a.val) ∈ endpoints i)) ↔ _
  rw [← hits_iff]
  exact and_iff_right_of_imp fun h he => (h.bounds hw).2.2 (congrArg Fin.val he)

private theorem lookup (i : Input) (x y : ℕ) :
    (¬ Hits i x y ∧ capacity i x y = 0) ∨
      ∃ e ∈ i.2.1, Joins e x y ∧ capacity i x y = e.2.2 := by
  unfold capacity
  cases h : i.2.1.find? (fun e => (e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)) with
  | none =>
    left
    refine ⟨?_, rfl⟩
    rintro ⟨e, he, hj⟩
    exact List.find?_eq_none.mp h e he (by simpa [Joins] using hj)
  | some e =>
    right
    exact ⟨e, List.mem_of_find?_eq_some h, by simpa [Joins] using List.find?_some h, rfl⟩

private theorem capacity_edge (hw : WellFormed i) {e : Triple} (he : e ∈ i.2.1) :
    capacity i e.1 e.2.1 = e.2.2 := by
  rcases lookup i e.1 e.2.1 with ⟨hn, -⟩ | ⟨d, hd, hj, hc⟩
  · exact (hn ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩).elim
  rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hde := List.inj_on_of_nodup_map (f := key) hw.1.1 hd he (Prod.ext h₁ h₂)
    exact hde ▸ hc
  · exact ((edgeInfo hw he).2.2.2 (List.mem_map.mpr ⟨d, hd, Prod.ext h₁ h₂⟩)).elim

private theorem amount_zero (hs : Supported i.2.1 es) (hn : ¬ Hits i x y) : amount es x y = 0 := by
  unfold amount
  have h : ∀ e ∈ es, ¬ (e.1 = x ∧ e.2.1 = y) := by
    rintro e he ⟨rfl, rfl⟩
    exact hn (hs e he)
  rw [List.map_congr_left (g := fun _ => 0) (fun e he => ite_eq_right (h e he)), List.sum_map_zero]

-- Each record contributes exactly once to the sum over the opposite endpoint.
private theorem sums (hw : WellFormed i) (hs : Supported i.2.1 es) (v : Fin i.1) :
    (∑ u : Fin i.1, amount es u v) = incoming es v ∧
      (∑ u : Fin i.1, amount es v u) = outgoing es v := by
  induction es with
  | nil => simp [amount, incoming, outgoing]
  | cons e es ih =>
    obtain ⟨hin, hout⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    have hh : Hits i e.1 e.2.1 := hs e List.mem_cons_self
    obtain ⟨ha, hb, -⟩ := hh.bounds hw
    let a : Fin i.1 := ⟨e.1, ha⟩
    let b : Fin i.1 := ⟨e.2.1, hb⟩
    have h₁ (u : Fin i.1) : (e.1 = u.val) ↔ a = u := by rw [Fin.ext_iff]
    have h₂ (u : Fin i.1) : (e.2.1 = u.val) ↔ b = u := by rw [Fin.ext_iff]
    simp only [amount, incoming, outgoing, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    unfold amount incoming at hin
    unfold amount outgoing at hout
    rw [hin, hout]
    simp [h₁, h₂, ite_and, @and_comm (a = v)]

private theorem valid_iff {st : Triple} (hw : WellFormed i) (hs : Supported i.2.1 es)
    (h₁ : st.1 < i.1) (h₂ : st.2.1 < i.1)
    (hc : ∀ a b : Fin i.1, amount es a b ≤ capacity i a b) :
    Valid i.2.1 st es ↔ CommodityFlow i st (fun a b => amount es a b) := by
  let s : Fin i.1 := ⟨st.1, h₁⟩
  let t : Fin i.1 := ⟨st.2.1, h₂⟩
  have conservation (v : Fin i.1) :
      (∑ u : Fin i.1, (amount es u v : ℝ)) = ∑ u : Fin i.1, (amount es v u : ℝ) ↔
        incoming es v = outgoing es v := by
    rw [← (sums hw hs v).1, ← (sums hw hs v).2]
    norm_cast
  have req : (st.2.2 : ℝ) ≤ (∑ u : Fin i.1, (amount es u t : ℝ)) -
      ∑ u : Fin i.1, (amount es t u : ℝ) ↔ st.2.2 + outgoing es t ≤ incoming es t := by
    rw [le_sub_iff_add_le, ← (sums hw hs t).1, ← (sums hw hs t).2]
    norm_cast
  constructor
  · rintro ⟨-, hr, h⟩
    refine ⟨h₁, h₂, ⟨fun _ _ => Nat.cast_nonneg _, fun a b => Nat.cast_le.mpr (hc a b),
      fun v hvs hvt => (conservation v).mpr ?_⟩, req.mpr hr⟩
    have hf (hb : VertexBalanced st es v) := hb.resolve_left (fun he => hvs (Fin.ext he))
      |>.resolve_left (fun he => hvt (Fin.ext he))
    by_cases hv : ∃ e ∈ es, e.1 = v.val ∨ e.2.1 = v.val
    · obtain ⟨e, he, heq⟩ := hv
      rcases heq with heq | heq
      · exact hf (heq ▸ (h e he).1)
      · exact hf (heq ▸ (h e he).2)
    · push Not at hv
      unfold incoming outgoing
      rw [List.map_congr_left (g := fun _ => 0) (fun e he => ite_eq_right (hv e he).2),
        List.map_congr_left (g := fun _ => 0) (fun e he => ite_eq_right (hv e he).1)]
  · rintro ⟨_, _, ⟨-, -, h⟩, hr⟩
    have hb (z : ℕ) (hz : z < i.1) : VertexBalanced st es z := by
      by_cases hzs : z = st.1
      · exact Or.inl hzs
      by_cases hzt : z = st.2.1
      · exact Or.inr (Or.inl hzt)
      exact Or.inr (Or.inr ((conservation ⟨z, hz⟩).mp
        (h _ (fun he => hzs (congrArg Fin.val he)) (fun he => hzt (congrArg Fin.val he)))))
    refine ⟨hs, req.mp hr, fun e he => ?_⟩
    have hh : Hits i e.1 e.2.1 := hs e he
    exact ⟨hb _ (hh.bounds hw).1, hb _ (hh.bounds hw).2.1⟩

private theorem sound {C : Cert} (h : Accepts i C) :
    WellFormed i ∧ UndirectedTwoCommodityIntegralFlowFeasible i := by
  obtain ⟨hw, hj, hL, hR⟩ := h
  have hc (a b : Fin i.1) : load C a b ≤ capacity i a b := by
    rcases lookup i a b with ⟨hn, hz⟩ | ⟨e, he, h, hc⟩
    · have hn' : ¬ Hits i b a := by rw [hits_iff, or_comm, ← hits_iff]; exact hn
      simp [load, amount_zero hL.1 hn, amount_zero hL.1 hn', amount_zero hR.1 hn,
        amount_zero hR.1 hn', hz]
    · rw [hc]
      have hh := hj e he
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rwa [h₁, h₂] at hh
      · rw [h₁, h₂] at hh
        unfold load at hh ⊢
        omega
  refine ⟨hw, fun a b => amount C.1 a b, fun a b => amount C.2 a b, fun a b _ => hc a b,
    (valid_iff hw hL.1 hw.2.2.1.1 hw.2.2.1.2.1 ?_).mp hL,
    (valid_iff hw hR.1 hw.2.2.2.1 hw.2.2.2.2.1 ?_).mp hR⟩ <;>
    intro a b <;> have := hc a b <;> unfold load at this <;> omega

/-! ### Writing one record per orientation -/

private def arcs (i : Input) : Finset (ℕ × ℕ) :=
  (endpoints i ++ (endpoints i).map Prod.swap).toFinset

private theorem mem_arcs : (x, y) ∈ arcs i ↔ Hits i x y := by
  rw [hits_iff]
  simp [arcs]

open PolyRaw in
private theorem writeFlow (hw : WellFormed i)
    {st : Triple} {F : Fin i.1 → Fin i.1 → ℕ} (hf : CommodityFlow i st F) :
    ∃ es : Records, Valid i.2.1 st es ∧ (∀ a b : Fin i.1, amount es a b = F a b) ∧
      (bitEncode es).length ≤ 4 * ((bitEncode i).length + 1) ^ 2 := by
  have hcap (a b : Fin i.1) : F a b ≤ capacity i a b := by
    obtain ⟨_, _, ⟨-, h, -⟩, -⟩ := hf
    exact Nat.cast_le (α := ℝ) |>.mp (h a b)
  let val (p : ℕ × ℕ) := if h : p.1 < i.1 ∧ p.2 < i.1 then F ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0
  let entry (p : ℕ × ℕ) := (p.1, p.2, val p)
  let es := (arcs i).toList.map entry
  have heq (a b : Fin i.1) : amount es a b = F a b := by
    have hsum : amount es a b =
        ∑ p ∈ arcs i, if p = (a.val, b.val) then val p else 0 := by
      unfold amount es
      rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
      apply Finset.sum_congr rfl
      intro p _
      simp [entry, Prod.ext_iff]
    rw [hsum, Finset.sum_ite_eq']
    split
    · simp [val, a.isLt, b.isLt]
    · rename_i hn
      rcases lookup i a b with ⟨-, hz⟩ | ⟨e, he, hj, -⟩
      · exact (Nat.eq_zero_of_le_zero ((hcap a b).trans_eq hz)).symm
      · exact (hn (mem_arcs.mpr ⟨e, he, hj⟩)).elim
  have hs : Supported i.2.1 es := by
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp he
    exact mem_arcs.mp (Finset.mem_toList.mp huv)
  refine ⟨es, ?_, heq, ?_⟩
  · obtain ⟨h₁, h₂, hflow⟩ := hf
    rw [valid_iff hw hs h₁ h₂ (fun a b => by rw [heq]; exact hcap a b), funext fun a =>
      funext (heq a)]
    exact ⟨h₁, h₂, hflow⟩
  · have hE := (length_encode_fst_le i.2).trans (length_encode_snd_le i)
    have hn : es.length ≤ 2 * (bitEncode i).length := by
      simp only [es, List.length_map, Finset.length_toList, arcs]
      apply (List.toFinset_card_le _).trans
      simp only [endpoints, List.length_append, List.length_map, ← two_mul]
      exact Nat.mul_le_mul_left _ ((length_le_encode_list _).trans hE)
    have hb : ∀ e ∈ es, (bitEncode e).length ≤ (bitEncode i).length := by
      intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp he
      have hh := mem_arcs.mp (Finset.mem_toList.mp huv)
      obtain ⟨hu, hv, -⟩ := hh.bounds hw
      obtain ⟨d, hd, hj, hc⟩ := (lookup i u v).resolve_left fun h => h.1 hh
      have hval : val (u, v) ≤ d.2.2 := by
        simpa [val, hu, hv, hc] using hcap ⟨u, hu⟩ ⟨v, hv⟩
      apply le_trans _ ((length_encode_mem_le hd).trans hE)
      have := length_encode_nat_mono hval
      simp only [entry, length_encode_prod]
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    apply (length_encode_list_le es _ hb).trans
    apply (Nat.mul_le_mul_right _ hn).trans
    nlinarith

private theorem complete (hw : WellFormed i) (hf : UndirectedTwoCommodityIntegralFlowFeasible i) :
    ∃ C : Cert, Accepts i C ∧ (bitEncode C).length ≤ 13 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨F, G, joint, hf, hg⟩ := hf
  obtain ⟨L, hl, hL, bl⟩ := writeFlow hw hf
  obtain ⟨R, hr, hR, br⟩ := writeFlow hw hg
  refine ⟨(L, R), ⟨hw, ?_, hl, hr⟩, ?_⟩
  · intro e he
    obtain ⟨hu, hv, -⟩ := edgeInfo hw he
    let a : Fin i.1 := ⟨e.1, hu⟩
    let b : Fin i.1 := ⟨e.2.1, hv⟩
    have ha := (adj_iff_hits hw a b).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    change amount L a b + amount L b a + amount R a b + amount R b a ≤ e.2.2
    rw [hL, hL, hR, hR, ← capacity_edge hw he]
    exact joint a b ha
  · simp only [PolyRaw.length_encode_prod (L, R)]
    have : 1 ≤ ((bitEncode i).length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega

/-- **UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem undirectedTwoCommodityIntegralFlow_mem_NP :
    undirectedTwoCommodityIntegralFlowDec ∈ Cslib.Complexity.NP := by
  have cT : PolyCanonical Triple := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have cR := polyCanonical_list cT
  have cI : PolyCanonical Input := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod cR (polyCanonical_prod cT cT))
  have hT : PolyDecodable Triple := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hR := polyDecodable_list hT
  have hI : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hR (polyDecodable_prod hT hT))
  refine mem_NP_of_polyRaw cI hI (polyCanonical_prod cR cR) (polyDecodable_prod hR hR)
    (P := fun i => WellFormed i ∧ UndirectedTwoCommodityIntegralFlowFeasible i)
    (fun s => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 13 * (Polynomial.X + 1) ^ 2) (fun i h => ?_)
  · cases hi : bitDecode (α := Input) s <;> simp [undirectedTwoCommodityIntegralFlowDec, hi]
  · simpa [check] using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow
