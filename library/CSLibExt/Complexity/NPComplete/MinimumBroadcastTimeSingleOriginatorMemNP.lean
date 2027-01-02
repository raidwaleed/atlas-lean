/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginatorDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Single-originator MINIMUM BROADCAST TIME belongs to NP

A certificate lists each vertex, its first reception time and its sender, in vertex order.
The originator has time zero. Every other vertex has an adjacent sender with a strictly
smaller time; no sender serves two different vertices at the same time. These local checks
suffice even when the binary deadline allows exponentially many idle rounds. The verifier
checks the input edge list directly as part of well-formedness.

On a yes-instance every vertex except the originator occurs in the edge list. Thus the
number of records is linear in the input length, and each time needs at most as many bits
as the deadline. The verifier compares binary numbers and loops over records, not rounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator

open MetaMathlibExt BitstringEncoding
open MinimumBroadcastTime (MinimumBroadcastTimeInstance MinimumBroadcastTimeFeasible Graph baseSet)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### First receptions -/

private structure Schedule (i : MinimumBroadcastTimeInstance) (t : Fin i.1 → ℕ)
    (p : Fin i.1 → Fin i.1) : Prop where
  deadline : ∀ v, t v ≤ i.2.2.2
  initial : ∀ v, t v = 0 ↔ v ∈ baseSet i
  sender : ∀ v, 0 < t v → (Graph i).Adj (p v) v ∧ t (p v) < t v
  unique : ∀ v w, 0 < t v → t v = t w → p v = p w → v = w

private theorem schedule_of_feasible {i : MinimumBroadcastTimeInstance}
    (h : MinimumBroadcastTimeFeasible i) : ∃ t p, Schedule i t p := by
  classical
  obtain ⟨V, E, h₀, hK, step⟩ := h
  have reached (v : Fin i.1) : ∃ j, v ∈ V j := ⟨_, hK.symm ▸ Set.mem_univ v⟩
  let t (v : Fin i.1) := Nat.find (reached v)
  have deadline (v) : t v ≤ i.2.2.2 := Nat.find_min' (reached v) (by rw [hK]; trivial)
  have before (v) (hv : 0 < t v) : v ∉ V (t v - 1) :=
    Nat.find_min (reached v) (Nat.sub_lt hv one_pos)
  have arrives (v) : ∃ u, 0 < t v → s(u, v) ∈ E (t v) ∧ u ∈ V (t v - 1) := by
    by_cases hv : 0 < t v
    · obtain ⟨-, orient, -, update⟩ := step (t v) hv (deadline v)
      have hnow : v ∈ V (t v) := Nat.find_spec (reached v)
      rw [update] at hnow
      obtain ⟨u, hu⟩ := hnow.resolve_left (before v hv)
      refine ⟨u, fun _ => ⟨hu, ?_⟩⟩
      obtain ⟨a, b, hab, ha, -⟩ := orient _ hu
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact (before v hv ha).elim
    · exact ⟨v, fun h' => (hv h').elim⟩
  choose p hp using arrives
  refine ⟨t, p, deadline, ?_, ?_, ?_⟩
  · intro v
    rw [← h₀]
    exact ⟨fun h => h ▸ (show v ∈ V (t v) from Nat.find_spec (reached v)),
      fun h => Nat.eq_zero_of_le_zero (Nat.find_min' (reached v) h)⟩
  · intro v hv
    obtain ⟨he, hu⟩ := hp v hv
    exact ⟨(step _ hv (deadline v)).1 he,
      lt_of_le_of_lt (Nat.find_min' (reached (p v)) hu) (Nat.sub_lt hv one_pos)⟩
  · intro v w hv ht heq
    have he := (hp w (ht ▸ hv)).1
    rw [← ht, ← heq] at he
    have eq : s(p v, v) = s(p v, w) := by
      by_contra hne
      exact (step _ hv (deadline v)).2.2.1 _ (hp v hv).1 _ he hne (p v)
        (Sym2.mem_iff.mpr (.inl rfl)) (Sym2.mem_iff.mpr (.inl rfl))
    rcases Sym2.eq_iff.mp eq with h | h
    · exact h.2
    · exact h.2.trans h.1

private theorem Schedule.feasible {i : MinimumBroadcastTimeInstance} {t p}
    (h : Schedule i t p) : MinimumBroadcastTimeFeasible i := by
  refine ⟨fun j => {v | t v ≤ j}, fun j => {e | ∃ v, t v = j ∧ e = s(p v, v)},
    Set.ext fun v => by simpa using h.initial v,
    Set.eq_univ_of_forall h.deadline, fun j hj _ => ?_⟩
  have earlier (v) (hv : t v = j) : t (p v) < j := by
    rw [← hv] at hj ⊢
    exact (h.sender v hj).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (h.sender v (hv.symm ▸ hj)).1
  · rintro _ ⟨v, hv, rfl⟩
    have := earlier v hv
    exact ⟨p v, v, rfl, show t (p v) ≤ j - 1 by omega, show ¬ t v ≤ j - 1 by omega⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne x hx hx'
    have hs := earlier v hv
    have hs' := earlier w hw
    apply hne
    suffices v = w by rw [this]
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hx' with he | he
    · exact h.unique v w (by omega) (hv.trans hw.symm) he
    · rw [he] at hs; omega
    · rw [he] at hv; omega
    · exact he
  · ext v
    change t v ≤ j ↔ t v ≤ j - 1 ∨ ∃ u w, t w = j ∧ s(u, v) = s(p w, w)
    constructor
    · intro hv
      by_cases he : t v = j
      · exact .inr ⟨p v, v, he, rfl⟩
      · exact .inl (by omega)
    · rintro (hv | ⟨u, w, hw, he⟩)
      · omega
      · rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact hw.le
        · exact (earlier w hw).le

/-! ### The decoded certificate -/

private abbrev Record := ℕ × ℕ × ℕ

-- Use the length of the supplied list, not the binary vertex count, to generate the keys.
private def Check (i : MinimumBroadcastTimeInstance) (R : List Record) : Prop :=
  WellFormed i ∧ R.length = i.1 ∧ R.map Prod.fst = List.range R.length ∧
    ∀ r ∈ R, r.2.1 ≤ i.2.2.2 ∧ r.2.2 < i.1 ∧
      ((r.1 ∈ i.2.2.1 ∧ r.2.1 = 0) ∨
       (r.1 ∉ i.2.2.1 ∧ ((r.2.2, r.1) ∈ i.2.1 ∨ (r.1, r.2.2) ∈ i.2.1) ∧
        (∃ s ∈ R, s.1 = r.2.2 ∧ s.2.1 < r.2.1) ∧
        ∀ s ∈ R, r.2.1 = s.2.1 → r.2.2 = s.2.2 → r.1 = s.1))

open Classical in
private theorem polyCheck : PolyRaw fun z : MinimumBroadcastTimeInstance × List Record =>
    decide (Check z.1 z.2) := by
  simp only [Check, WellFormed, MinimumBroadcastTime.WellFormed, ← List.dedup_eq_self,
    ne_eq, ← Nat.not_lt, Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem,
    List.decide_exists_mem]
  simp only [imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

private theorem check_sound {i : MinimumBroadcastTimeInstance} {R : List Record}
    (hc : Check i R) : WellFormed i ∧ MinimumBroadcastTimeFeasible i := by
  obtain ⟨hw, hlen, hkeys, hr⟩ := hc
  refine ⟨hw, ?_⟩
  rw [hlen] at hkeys
  have nd : (R.map Prod.fst).Nodup := hkeys.symm ▸ List.nodup_range
  have cover (v : Fin i.1) : ∃ r ∈ R, r.1 = v.val := by
    apply (List.mem_map (f := Prod.fst) (l := R)).mp
    rw [hkeys]
    exact List.mem_range.mpr v.isLt
  choose recOf hmem hkey using cover
  let t (v) := (recOf v).2.1
  let p (v) : Fin i.1 := ⟨(recOf v).2.2, (hr _ (hmem v)).2.1⟩
  have info (v) := (hr _ (hmem v)).2.2
  have earlier (v) (hv : v ∉ baseSet i) :
      ((p v).val, v.val) ∈ i.2.1 ∨ (v.val, (p v).val) ∈ i.2.1 := by
    have hn : (recOf v).1 ∉ i.2.2.1 := hkey v ▸ hv
    rw [← hkey v]
    exact ((info v).resolve_left fun h => hn h.1).2.1
  have aux (v) (hv : v ∉ baseSet i) : t (p v) < t v := by
    have hn : (recOf v).1 ∉ i.2.2.1 := hkey v ▸ hv
    obtain ⟨s, hs, he, htime⟩ := ((info v).resolve_left fun h => hn h.1).2.2.1
    have eq := List.inj_on_of_nodup_map nd hs (hmem (p v)) (he.trans (hkey (p v)).symm)
    rw [eq] at htime
    exact htime
  have zero (v) : t v = 0 ↔ v ∈ baseSet i := by
    by_cases hv : v ∈ baseSet i
    · have hy : (recOf v).1 ∈ i.2.2.1 := hkey v ▸ hv
      exact ⟨fun _ => hv, fun _ => ((info v).resolve_right fun h => h.1 hy).2⟩
    · have := aux v hv
      exact iff_of_false (by omega) hv
  have h : Schedule i t p := by
    refine ⟨fun v => (hr _ (hmem v)).1, zero, ?_, ?_⟩
    · intro v hv
      have hn := mt (zero v).mpr hv.ne'
      have hlt := aux v hn
      refine ⟨?_, hlt⟩
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun he => hlt.ne (congrArg t he), earlier v hn⟩
    · intro v w hv he hp
      have hy := (info v).resolve_left fun h => hv.ne' h.2
      exact Fin.ext ((hkey v).symm.trans ((hy.2.2.2 _ (hmem w) he (congrArg Fin.val hp)).trans
        (hkey w)))
  exact h.feasible

private theorem vertex_bound {i : MinimumBroadcastTimeInstance} {t p}
    (s : Schedule i t p) (hb : i.2.2.1.length = 1) : i.1 ≤ 1 + 2 * i.2.1.length := by
  have sub : List.range i.1 ⊆ i.2.2.1 ++ (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
    intro a ha
    let v : Fin i.1 := ⟨a, List.mem_range.mp ha⟩
    apply List.mem_append.mpr
    by_cases hz : t v = 0
    · exact .inl ((s.initial v).mp hz)
    have hadj := (s.sender v (Nat.pos_of_ne_zero hz)).1
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    right
    apply List.mem_append.mpr
    rcases hadj.2 with he | he
    · exact .inr (List.mem_map.mpr ⟨_, he, rfl⟩)
    · exact .inl (List.mem_map.mpr ⟨_, he, rfl⟩)
  simpa [hb, two_mul] using List.nodup_range.length_le_of_subset sub

private theorem check_complete {i : MinimumBroadcastTimeInstance}
    (hw : WellFormed i) (hf : MinimumBroadcastTimeFeasible i) :
    ∃ R, Check i R ∧
      (bitEncode R).length ≤ (bitEncode i).length * (4 * (bitEncode i).length + 1) := by
  obtain ⟨t, p, s⟩ := schedule_of_feasible hf
  let row (v : Fin i.1) : Record := (v.val, t v, (p v).val)
  let R := List.ofFn row
  refine ⟨R, ⟨hw, List.length_ofFn, ?_, ?_⟩, ?_⟩
  · rw [show R.length = i.1 from List.length_ofFn, List.map_ofFn, List.ofFn_eq_map]
    exact List.map_coe_finRange_eq_range
  · intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨s.deadline v, (p v).isLt, ?_⟩
    by_cases hz : t v = 0
    · exact .inl ⟨(s.initial v).mp hz, hz⟩
    have hpos := Nat.pos_of_ne_zero hz
    obtain ⟨hadj, hlt⟩ := s.sender v hpos
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    refine .inr ⟨mt (s.initial v).mpr hz, hadj.2,
      ⟨row (p v), List.mem_ofFn.mpr ⟨_, rfl⟩, rfl, hlt⟩, ?_⟩
    intro r hr he hp
    obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hr
    exact congrArg Fin.val (s.unique v w hpos he (Fin.ext hp))
  · have hlen : R.length ≤ (bitEncode i).length := by
      have := vertex_bound s hw.2
      have := PolyRaw.length_le_encode_list i.2.1
      simp only [R, List.length_ofFn, PolyRaw.length_encode_prod]
      omega
    refine (PolyRaw.length_encode_list_le R (2 * (bitEncode i).length) ?_).trans
      (Nat.mul_le_mul hlen (by omega))
    intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    have := PolyRaw.length_encode_nat_mono v.isLt.le
    have := PolyRaw.length_encode_nat_mono (p v).isLt.le
    have := PolyRaw.length_encode_nat_mono (s.deadline v)
    simp only [row, PolyRaw.length_encode_prod]
    omega

/-- **MINIMUM BROADCAST TIME belongs to NP with a single originator.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumBroadcastTimeSingleOriginator_mem_NP :
    minimumBroadcastTimeSingleOriginatorDec ∈ Cslib.Complexity.NP := by
  classical
  have can := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dec := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumBroadcastTimeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list can)
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dec)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat can))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat dec)) ?_ polyCheck
    (fun _ _ h => check_sound (of_decide_eq_true h)) (Polynomial.X * (4 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := MinimumBroadcastTimeInstance) x <;>
      simp [minimumBroadcastTimeSingleOriginatorDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
