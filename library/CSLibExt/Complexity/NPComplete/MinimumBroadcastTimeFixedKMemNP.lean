/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedKDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM BROADCAST TIME for fixed K belongs to NP

Let `n` be the vertex count of the instance. A certificate is a list of calls `(u, t, v)`: at step
`t` the vertex `u` informs the vertex `v`. The verifier checks that the edge list of the instance
describes a simple graph, and that the base list followed by the receivers `v` has `n` distinct
entries below `n`. This says at once that the base list consists of distinct vertices and that
every other vertex receives exactly one call. The verifier also checks that no vertex makes two
calls at the same step, and that each call uses an edge of the graph at a step from `1` to `K`, with
a caller `u` that lies in the base list or receives its own call at an earlier step. It never
enumerates `Fin n` from the binary vertex count.

To build a certificate from a broadcast, record for each vertex outside the base set the first step
at which it is informed and its caller at that step. The receivers are distinct endpoints of edges,
so this list has at most twice as many calls as there are input edges. Since `K` is fixed, its
encoded length is polynomially bounded in the length of the encoded instance.

The certificates of `CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeMemNP`, where `K` is part
of the instance, also record an arrival time and a caller for each vertex outside the base set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

open MinimumBroadcastTime
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := MinimumBroadcastTimeFixedKInstance

-- A call `(u, t, v)`: at step `t`, the vertex `u` informs the vertex `v`.
private abbrev Call := ℕ × ℕ × ℕ

-- The conditions of `WellFormed (withBound K i)` on the base list follow from those on `D`.
private def Check (K : ℕ) (i : Input) (C : List Call) : Prop :=
  let D := i.2.2 ++ C.map fun c => c.2.2
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    D.Nodup ∧ (∀ v ∈ D, v < i.1) ∧ D.length = i.1 ∧ (C.map fun c => (c.1, c.2.1)).Nodup ∧
    ∀ c ∈ C, 0 < c.2.1 ∧ c.2.1 ≤ K ∧ ((c.1, c.2.2) ∈ i.2.1 ∨ (c.2.2, c.1) ∈ i.2.1) ∧
      (c.1 ∈ i.2.2 ∨ ∃ d ∈ C, d.2.2 = c.1 ∧ d.2.1 < c.2.1)

private instance instDecidableCheck (K : ℕ) (i : Input) (C : List Call) :
    Decidable (Check K i C) := by
  unfold Check
  infer_instance

private theorem sound {K : ℕ} (hK : 0 < K) {i : Input} {C : List Call} (h : Check K i C) :
    WellFormed (withBound K i) ∧ MinimumBroadcastTimeFeasible (withBound K i) := by
  obtain ⟨n, E, A⟩ := i
  obtain ⟨hE, hD, hn, hl, hs, hC⟩ := h
  dsimp only at hD hn hl hC
  obtain ⟨hA, hr, hd⟩ := List.nodup_append.mp hD
  refine ⟨⟨hE, hA, fun v h => hn v (List.mem_append_left _ h), hK⟩,
    fun j => {v | v.val ∈ A ∨ ∃ c ∈ C, c.2.2 = v.val ∧ c.2.1 ≤ j},
    fun j => {e | ∃ a b : Fin n, (a.val, j, b.val) ∈ C ∧ e = s(a, b)}, ?_, ?_, fun j hj _ => ?_⟩
  · ext v
    exact or_iff_left fun ⟨c, hc, _, h⟩ => (hC c hc).1.not_ge h
  · refine Set.eq_univ_of_forall fun v => ?_
    have hp := (hD.subperm fun a h => List.mem_range.mpr (hn a h)).perm_of_length_le (by simp [hl])
    rcases List.mem_append.mp (hp.mem_iff.mpr (List.mem_range.mpr v.isLt)) with h | h
    · exact .inl h
    · obtain ⟨c, hc, h⟩ := List.mem_map.mp h
      exact .inr ⟨c, hc, h, (hC c hc).2.1⟩
  have ends {a b : Fin n} (h : (a.val, j, b.val) ∈ C) :
      (a.val ∈ A ∨ ∃ c ∈ C, c.2.2 = a.val ∧ c.2.1 ≤ j - 1) ∧
        ¬(b.val ∈ A ∨ ∃ c ∈ C, c.2.2 = b.val ∧ c.2.1 ≤ j - 1) := by
    refine ⟨(hC _ h).2.2.2.imp_right fun ⟨d, hd, he, hlt⟩ => ⟨d, hd, he, Nat.le_pred_of_lt hlt⟩, ?_⟩
    rintro (hb | ⟨c, hc, he, hle⟩)
    · exact hd _ hb _ (List.mem_map_of_mem h) rfl
    · obtain rfl := List.inj_on_of_nodup_map hr hc h he
      dsimp only at hle
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, b, h, rfl⟩
    exact ⟨fun hab : a = b => (ends h).2 (hab ▸ (ends h).1), (hC _ h).2.2.1⟩
  · rintro _ ⟨a, b, h, rfl⟩
    exact ⟨a, b, rfl, ends h⟩
  · rintro _ ⟨a, b, h, rfl⟩ _ ⟨c, d, h', rfl⟩ hne x hx hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · have eq := List.inj_on_of_nodup_map hs h h' rfl
      exact hne (congrArg _ (Fin.ext (congrArg (fun c => c.2.2) eq)))
    · exact (ends h').2 (ends h).1
    · exact (ends h).2 (ends h').1
    · have eq := List.inj_on_of_nodup_map hr h h' rfl
      exact hne (by rw [Fin.ext (congrArg Prod.fst eq)])
  · ext v
    constructor
    · rintro (h | ⟨⟨a, t, b⟩, hc, rfl, ht⟩)
      · exact .inl (.inl h)
      rcases Nat.lt_or_eq_of_le ht with h | rfl
      · exact .inl (.inr ⟨_, hc, rfl, Nat.le_pred_of_lt h⟩)
      have ha : a < n := by
        rcases (hC _ hc).2.2.1 with h | h
        · exact (hE.2 _ h).1
        · exact (hE.2 _ h).2.1
      exact .inr ⟨⟨a, ha⟩, ⟨a, ha⟩, v, hc, rfl⟩
    · rintro ((h | ⟨c, hc, he, hle⟩) | ⟨u, a, b, h, eq⟩)
      · exact .inl h
      · exact .inr ⟨c, hc, he, hle.trans (Nat.sub_le _ _)⟩
      rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨_, h, rfl, le_rfl⟩
      · exact (ends h).1.imp_right fun ⟨c, hc, he, hle⟩ => ⟨c, hc, he, hle.trans (Nat.sub_le _ _)⟩

private theorem complete {K : ℕ} {i : Input} (hw : WellFormed (withBound K i))
    (hf : MinimumBroadcastTimeFeasible (withBound K i)) :
    ∃ C, Check K i C ∧ (bitEncode C).length ≤
      (bitEncode i).length * (6 * (bitEncode i).length + (4 * K.size + 5)) := by
  classical
  obtain ⟨n, E, A⟩ := i
  obtain ⟨V, F, h0, hV, hs⟩ := hf
  dsimp only [withBound] at V F h0 hV hs
  have ex (v : Fin n) : ∃ j, v ∈ V j := ⟨K, hV ▸ Set.mem_univ v⟩
  let t (v : Fin n) := Nat.find (ex v)
  have ht (v : Fin n) : t v ≤ K := Nat.find_min' _ (hV ▸ Set.mem_univ v)
  have call (v : Fin n) : ∃ u, v.val ∉ A → 0 < t v ∧ s(u, v) ∈ F (t v) ∧ u ∈ V (t v - 1) := by
    by_cases hv : v.val ∈ A
    · exact ⟨v, (absurd hv ·)⟩
    have hpos : 0 < t v := (Nat.find_pos _).mpr (h0 ▸ hv)
    have hnot : v ∉ V (t v - 1) := Nat.find_min (ex v) (Nat.pred_lt hpos.ne')
    obtain ⟨-, hone, -, he⟩ := hs (t v) hpos (ht v)
    have hin : v ∈ V (t v) := Nat.find_spec (ex v)
    rw [he] at hin
    obtain ⟨u, hu⟩ := hin.resolve_left hnot
    obtain ⟨a, b, he, ha, -⟩ := hone _ hu
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, fun _ => ⟨hpos, hu, ha⟩⟩
    · exact absurd ha hnot
  choose u hu using call
  let L := (List.finRange n).filter fun v => v.val ∉ A
  let C : List Call := L.map fun v => ((u v).val, t v, v.val)
  have mem (v) : v ∈ L ↔ v.val ∉ A := by simp [L]
  have nd : L.Nodup := (List.nodup_finRange n).filter _
  have hr : C.map (fun c => c.2.2) = L.map Fin.val := by simp [C]
  have hrn : (L.map Fin.val).Nodup := nd.map Fin.val_injective
  have hD : (A ++ L.map Fin.val).Nodup := List.nodup_append.mpr ⟨hw.2.1, hrn, fun a ha b hb h => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact (mem v).mp hv (h ▸ ha)⟩
  have hn (v) : v ∈ A ++ L.map Fin.val ↔ v < n := by
    rw [List.mem_append]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | h)
      · exact hw.2.2.1 v h
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
        exact v.isLt
    · by_cases hv : v ∈ A
      · exact .inl hv
      · exact .inr (List.mem_map.mpr ⟨⟨v, h⟩, (mem _).mpr hv, rfl⟩)
  have edge (v : Fin n) (hv : v ∈ L) : ((u v).val, v.val) ∈ E ∨ (v.val, (u v).val) ∈ E := by
    obtain ⟨hpos, hF, -⟩ := hu v ((mem v).mp hv)
    exact ((hs _ hpos (ht v)).1 hF).2
  refine ⟨C, ⟨hw.1, ?_, ?_, ?_, ?_, fun c hc => ?_⟩, ?_⟩
  · rwa [hr]
  · rw [hr]
    exact fun v => (hn v).mp
  · rw [hr]
    simpa using ((List.perm_ext_iff_of_nodup hD List.nodup_range).mpr fun v => by
      rw [hn, List.mem_range]).length_eq
  · rw [List.map_map]
    refine nd.map_on fun v hv w hw he => ?_
    obtain ⟨hu', ht'⟩ : u v = u w ∧ t v = t w := by simpa [Fin.ext_iff] using he
    obtain ⟨hpos, hv, -⟩ := hu v ((mem v).mp hv)
    obtain ⟨-, hw, -⟩ := hu w ((mem w).mp hw)
    rw [← hu', ← ht'] at hw
    by_contra hne
    exact (hs _ hpos (ht v)).2.2.1 _ hv _ hw (hne <| Sym2.congr_right.mp ·) (u v)
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hpos, -, hV⟩ := hu v ((mem v).mp hv)
    exact ⟨hpos, ht v, edge v hv, or_iff_not_imp_left.mpr fun h =>
      ⟨_, List.mem_map_of_mem ((mem (u v)).mpr h), rfl,
        (Nat.find_min' _ hV).trans_lt (Nat.pred_lt hpos.ne')⟩⟩
  · have hsub : L.map Fin.val ⊆ E.map Prod.fst ++ E.map Prod.snd := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      rcases edge v hv with h | h
      · exact List.mem_append_right _ (List.mem_map_of_mem h)
      · exact List.mem_append_left _ (List.mem_map_of_mem h)
    have hlen := (hrn.subperm hsub).length_le
    simp only [List.length_append, List.length_map] at hlen
    have hE := PolyRaw.length_le_encode_list E
    refine (PolyRaw.length_encode_list_le C (3 * n.size + 2 * K.size + 2) fun c hc => ?_).trans ?_
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
      have h₁ := Nat.size_le_size (u v).isLt.le
      have h₂ := Nat.size_le_size v.isLt.le
      have h₃ := Nat.size_le_size (ht v)
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · simp only [C, List.length_map, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck (K : ℕ) : PolyRaw fun q : Input × List Call =>
    decide (Check K q.1 q.2) := by
  simp only [Check, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **MINIMUM BROADCAST TIME belongs to NP for every fixed `K ≥ 4`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumBroadcastTimeFixedK_mem_NP (K : ℕ) (hK : 4 ≤ K) :
    minimumBroadcastTimeFixedKDec K ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := Input) (β := List Call)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
      (polyCanonical_list cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
      (polyDecodable_list dn)))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    (P := fun i => WellFormed (withBound K i) ∧ MinimumBroadcastTimeFeasible (withBound K i))
    (fun x => ?_) (polyCheck K) (fun _ _ h => sound (by omega) (of_decide_eq_true h))
    (.X * (6 * .X + .C (4 * K.size + 5))) fun i h => ?_
  · cases h : bitDecode (α := Input) x <;> simp [minimumBroadcastTimeFixedKDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
