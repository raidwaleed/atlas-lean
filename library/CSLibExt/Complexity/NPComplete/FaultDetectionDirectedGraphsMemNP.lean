/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FaultDetectionDirectedGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Fault detection in directed graphs belongs to NP

The binary vertex count can be much larger than the arc list. A certificate consists of a table
of reachability between the ends of arcs and a list of tests covering these ends. Every other
vertex is isolated and requires its own diagonal test, so the verifier checks the budget by
counting the ends of arcs, without enumerating the isolated vertices.

The table contains the diagonal, is closed under extending by one arc and has no entry that
reverses an arc. These conditions certify acyclicity. Conversely every entry off the diagonal must
split off a last arc, so well-founded induction in the certified DAG rules out spurious
reachability.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs

open BitstringEncoding Relation
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Pairs := List (ℕ × ℕ)

-- The vertices that meet an arc, each listed once.
private def ends (E : Pairs) : List ℕ := (E.map Prod.fst ++ E.map Prod.snd).dedup

private theorem mem_ends {E : Pairs} {v : ℕ} : v ∈ ends E ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := by
  simp only [ends, List.mem_dedup, List.mem_append, List.mem_map, ← exists_or, ← and_or_left]

private theorem ends_lt {E : Pairs} {n v : ℕ} (he : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (h : v ∈ ends E) : v < n := by
  obtain ⟨e, hm, rfl | rfl⟩ := mem_ends.mp h
  exacts [(he e hm).1, (he e hm).2]

private theorem card_ends (E : Pairs) : (ends E).toFinset.card = (ends E).length :=
  List.toFinset_card_of_nodup (List.nodup_dedup _)

-- The budget `K` must cover the tests in `c.2` and one test for each vertex that meets no arc.
private def Check (i : FaultDetectionDirectedGraphsInstance) (c : Pairs × Pairs) : Prop :=
  i.2.1.Nodup ∧ 0 < i.2.2 ∧ ¬ i.2.2 + (ends i.2.1).length < i.1 + c.2.length ∧
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ (e.2, e.1) ∉ c.1) ∧
  (∀ v ∈ ends i.2.1, (v, v) ∈ c.1 ∧ ∃ p ∈ c.2, (p.1, v) ∈ c.1 ∧ (v, p.2) ∈ c.1) ∧
  (∀ p ∈ c.1, (∀ e ∈ i.2.1, e.1 = p.2 → (p.1, e.2) ∈ c.1) ∧
    (p.1 = p.2 ∨ ∃ e ∈ i.2.1, e.2 = p.2 ∧ (p.1, e.1) ∈ c.1)) ∧
  ∀ p ∈ c.2, p.1 < i.1 ∧ p.2 < i.1 ∧ ∀ e ∈ i.2.1, e.2 ≠ p.1 ∧ e.1 ≠ p.2

/-! ### Soundness -/

private theorem sound {i : FaultDetectionDirectedGraphsInstance} {c : Pairs × Pairs}
    (h : Check i c) : WellFormed i ∧ FaultDetectionDirectedGraphsFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨R, T⟩ := c
  obtain ⟨hn, hk, hb, he, hv, hR, hT⟩ := h
  dsimp only at hn hk hb he hv hR hT
  have he' : ∀ e ∈ E, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  let G := (Graph (n, E, K)).Adj
  have sub {u v : Fin n} (h : ReflTransGen G u v) (hu : (u.val, u.val) ∈ R) :
      (u.val, v.val) ∈ R := by
    induction h with
    | refl => exact hu
    | @tail y z _ ha ih => exact (hR _ ih).1 (y.val, z.val) ha rfl
  have ac (v : Fin n) : ¬ TransGen G v v := fun h => by
    obtain ⟨u, hu, ha⟩ := TransGen.tail'_iff.mp h
    exact (he _ ha).2.2 (sub hu (hv _ (mem_ends.mpr ⟨_, ha, .inr rfl⟩)).1)
  have : Std.Irrefl (TransGen G) := ⟨ac⟩
  have reach (u v : Fin n) (h : (u.val, v.val) ∈ R) : ReflTransGen G u v := by
    induction v using (Finite.wellFounded_of_trans_of_irrefl (TransGen G)).induction with
    | _ v ih =>
      rcases (hR _ h).2 with h | ⟨e, hm, hev, h⟩
      · exact (Fin.ext h : u = v) ▸ .refl
      · have ha : G ⟨e.1, (he e hm).1⟩ v := by
          change (e.1, v.val) ∈ E
          rwa [← show e.2 = v.val from hev]
        exact (ih _ (.single ha) h).tail ha
  -- The listed tests and one diagonal test for each isolated vertex.
  let I := Finset.range n \ (ends E).toFinset
  let D := T.toFinset ∪ I.image fun v => (v, v)
  have hD : D.card ≤ K := by
    have hs : (ends E).toFinset ⊆ Finset.range n := fun v h =>
      Finset.mem_range.mpr (ends_lt he' (List.mem_toFinset.mp h))
    have hc := Finset.card_le_card hs
    have hI : I.card = _ := Finset.card_sdiff_of_subset hs
    rw [Finset.card_range, card_ends] at hc hI
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add T.toFinset_card_le Finset.card_image_le).trans (by omega))
  let f (p : Fin n × Fin n) := (p.1.val, p.2.val)
  refine ⟨⟨hn, he', ac, hk⟩,
    Finset.univ.filter fun p => f p ∈ D, ?_, fun p hp => ?_, fun v => ?_⟩
  · refine (Finset.card_le_card_of_injOn f (fun p hp => (Finset.mem_filter.mp hp).2) ?_).trans hD
    exact fun p _ q _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · rcases Finset.mem_union.mp (Finset.mem_filter.mp hp).2 with h | h
    · have := (hT _ (List.mem_toFinset.mp h)).2.2
      exact ⟨fun u hu => (this _ hu).1 rfl, fun u hu => (this _ hu).2 rfl⟩
    · obtain ⟨v, hv, h⟩ := Finset.mem_image.mp h
      have hv := (Finset.mem_sdiff.mp hv).2
      rw [List.mem_toFinset, mem_ends] at hv
      exact ⟨fun u hu => hv ⟨_, hu, .inr (congrArg Prod.fst h).symm⟩,
        fun u hu => hv ⟨_, hu, .inl (congrArg Prod.snd h).symm⟩⟩
  · by_cases h : v.val ∈ ends E
    · obtain ⟨p, hp, h₁, h₂⟩ := (hv _ h).2
      obtain ⟨h₃, h₄, -⟩ := hT p hp
      exact ⟨(⟨p.1, h₃⟩, ⟨p.2, h₄⟩), by simp [D, f, hp], reach _ _ h₁, reach _ _ h₂⟩
    · exact ⟨(v, v), by simp [I, D, f, h], .refl, .refl⟩

/-! ### Constructing a small certificate -/

private theorem complete {i : FaultDetectionDirectedGraphsInstance} (hw : WellFormed i)
    (hf : FaultDetectionDirectedGraphsFeasible i) : ∃ c, Check i c ∧ (bitEncode c).length ≤
      12 * (bitEncode i).length ^ 2 * (6 * (bitEncode i).length + 3) + 1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, he, hac, hk⟩ := hw
  obtain ⟨T, ht, hio, hc⟩ := hf
  dsimp only at hn he hk ht
  let G := (Graph (n, E, K)).Adj
  let S := (ends E).toFinset
  have hS : S.card = (ends E).length := card_ends E
  have mS {v : ℕ} : v ∈ S ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := List.mem_toFinset.trans mem_ends
  have lt {v : ℕ} (h : v ∈ S) : v < n := ends_lt he (List.mem_toFinset.mp h)
  have arc {u v : Fin n} (h : G u v) : u.val ∈ S ∧ v.val ∈ S :=
    ⟨mS.mpr ⟨_, h, .inl rfl⟩, mS.mpr ⟨_, h, .inr rfl⟩⟩
  have mem {u v : Fin n} (h : ReflTransGen G u v) : u.val ∈ S ↔ v.val ∈ S := by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans ⟨fun _ => (arc h).2, fun _ => (arc h).1⟩
  let R := (S ×ˢ S).filter fun p => ∃ u v : Fin n, (u.val, v.val) = p ∧ ReflTransGen G u v
  let U := (S ×ˢ S).filter fun p => ∃ t ∈ T, (t.1.val, t.2.val) = p
  have mR {u v : Fin n} (hu : u.val ∈ S) (h : ReflTransGen G u v) : (u.val, v.val) ∈ R.toList := by
    simp only [R, Finset.mem_toList, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hu, (mem h).mp hu⟩, u, v, rfl, h⟩
  let L := (bitEncode (n, E, K)).length
  have small {A : Finset (ℕ × ℕ)} (h : A ⊆ S ×ˢ S) :
      (bitEncode A.toList).length ≤ 4 * L ^ 2 * (6 * L + 3) := by
    have hL : n.size ≤ L ∧ E.length ≤ L := by
      have := length_le_length_bitEncode E
      simp only [L, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hS' : S.card ≤ 2 * L := by
      have := (List.dedup_sublist (E.map Prod.fst ++ E.map Prod.snd)).length_le
      rw [List.length_append, List.length_map, List.length_map] at this
      exact hS.trans_le (this.trans (by omega))
    refine (length_bitEncode_list_le (m := 3 * L + 1) fun p hp => ?_).trans
      (Nat.mul_le_mul ?_ (by omega))
    · have hp := Finset.mem_product.mp (h (Finset.mem_toList.mp hp))
      have h₁ := Nat.size_le_size (lt hp.1).le
      have h₂ := Nat.size_le_size (lt hp.2).le
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    · rw [Finset.length_toList]
      refine (Finset.card_le_card h).trans ?_
      rw [Finset.card_product]
      exact (Nat.mul_le_mul hS' hS').trans_eq (by ring)
  refine ⟨(R.toList, U.toList), ⟨hn, hk, ?_, fun ⟨a, b⟩ hm => ⟨(he _ hm).1, (he _ hm).2,
    fun h => ?_⟩, fun v hv => ?_, fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
  · -- Each isolated vertex is the first vertex of some test outside `U`.
    have h₁ : U.card ≤ (T.filter fun t => t.1.val ∈ S).card :=
      Finset.card_le_card_of_surjOn (fun t => (t.1.val, t.2.val)) fun p hp => by
        obtain ⟨hp, t, hm, rfl⟩ := Finset.mem_filter.mp hp
        exact ⟨t, Finset.mem_filter.mpr ⟨hm, (Finset.mem_product.mp hp).1⟩, rfl⟩
    have h₂ : (Finset.range n \ S).card ≤ (T.filter fun t => ¬ t.1.val ∈ S).card :=
      Finset.card_le_card_of_surjOn (fun t => t.1.val) fun v hv => by
        obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨t, hm, h, -⟩ := hc ⟨v, Finset.mem_range.mp hv⟩
        rcases h.cases_tail with h | ⟨_, _, ha⟩
        · have h : v = t.1.val := congrArg Fin.val h
          exact ⟨t, Finset.mem_filter.mpr ⟨hm, h ▸ hn⟩, h.symm⟩
        · exact (hn (arc ha).2).elim
    have h₃ := Finset.le_card_sdiff S (Finset.range n)
    have h₄ := T.card_filter_add_card_filter_not fun t => t.1.val ∈ S
    rw [Finset.card_range] at h₃
    rw [Finset.length_toList]
    dsimp only
    omega
  · obtain ⟨-, u, v, hp, hr⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact hac u (.tail' hr hm)
  · have hs : v ∈ S := List.mem_toFinset.mpr hv
    obtain ⟨t, hm, h₁, h₂⟩ := hc ⟨v, lt hs⟩
    have h := (mem h₁).mpr hs
    exact ⟨mR (u := ⟨v, lt hs⟩) hs .refl, (t.1.val, t.2.val), Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h, (mem h₂).mp hs⟩, t, hm, rfl⟩),
      mR h h₁, mR hs h₂⟩
  · obtain ⟨hs, u, v, rfl, h⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    have hu := (Finset.mem_product.mp hs).1
    constructor
    · rintro ⟨_, b⟩ hm rfl
      exact mR (v := ⟨b, (he _ hm).2⟩) hu (h.tail hm)
    · rcases h.cases_tail with h | ⟨w, h, ha⟩
      · exact .inl (congrArg Fin.val h.symm)
      · exact .inr ⟨_, ha, rfl, mR hu h⟩
  · obtain ⟨-, t, hm, rfl⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    obtain ⟨hi, ho⟩ := hio t hm
    refine ⟨t.1.isLt, t.2.isLt, fun ⟨a, b⟩ hm => ⟨?_, ?_⟩⟩ <;> rintro rfl
    exacts [hi ⟨a, (he _ hm).1⟩ hm, ho ⟨b, (he _ hm).2⟩ hm]
  · rw [length_bitEncode_prod]
    have h₁ := small (Finset.filter_subset _ _ : R ⊆ _)
    have h₂ := small (Finset.filter_subset _ _ : U ⊆ _)
    dsimp only
    linarith

/-! ### The polynomial-time verifier -/

open Classical in
private theorem polyRaw_check : PolyRaw fun z : FaultDetectionDirectedGraphsInstance ×
    Pairs × Pairs => decide (Check z.1 z.2) := by
  simp only [Check, ends, ne_eq, ← List.dedup_eq_self, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  -- Expand the implication only after converting bounded quantifiers.
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

/-- **FAULT DETECTION IN DIRECTED GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem faultDetectionDirectedGraphs_mem_NP :
    faultDetectionDirectedGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := FaultDetectionDirectedGraphsInstance) (β := Pairs × Pairs)
    ?_ ?_ ?_ ?_ (P := fun i => WellFormed i ∧ FaultDetectionDirectedGraphsFeasible i)
    (fun x => ?_) polyRaw_check (fun _ _ h => sound (of_decide_eq_true h))
    (12 * Polynomial.X ^ 2 * (6 * Polynomial.X + 3) + 1) fun i h => ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := FaultDetectionDirectedGraphsInstance) x <;>
      simp [faultDetectionDirectedGraphsDec, h]
  · obtain ⟨c, hc, hs⟩ := complete h.1 h.2
    exact ⟨c, decide_eq_true hc, by simpa using hs⟩

end MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs
