/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TREEWIDTH OF COCOMPARABILITY GRAPHS belongs to NP

The vertex count is in binary, so the verifier checks the edge list directly, without looping
over all vertices. It requires a well-formed simple edge list and distinct, in-range row labels
covering all endpoints. In `sound`, vertices without rows are therefore isolated. We give them
singleton bags for `Treewidth.treewidthAtMost_of_rankedBags` and put them above the labelled
vertices in increasing order of index when extending the orientation to the complement.

For a well-formed instance whose complement is a comparability graph and whose treewidth is at
most the given bound, `complete` constructs one ranked bag per endpoint and a transitive
orientation of the non-adjacent pairs of endpoints. This accepted certificate has encoded length
at most `14 * (m + 1) ^ 3`, where `m` is the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability

open Treewidth MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × List ℕ
private abbrev Cert := List Row × Pairs

variable {n k : ℕ} {E : Pairs}

private def joins (E : Pairs) : ℕ → ℕ → Prop :=
  (SimpleGraph.fromRel fun a b => (a, b) ∈ E).Adj

private theorem joins_iff (u v : Fin n) :
    joins E u v ↔ (Cslib.Complexity.Karp.edgeGraph n E).Adj u v := by
  simp only [joins, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj]

private def keyed (R : List Row) (v : ℕ) : Prop :=
  ∃ r ∈ R, r.1 = v

private def rowCheck (k : ℕ) (E : Pairs) (R : List Row) (r : Row) : Prop :=
  r.2.2.length ≤ k ∧
  (∀ s ∈ R, joins E r.1 s.1 → s.1 ∈ r.2.2 ∨ r.1 ∈ s.2.2) ∧
  (r.2.2.length = 0 ∨ ∃ p ∈ R, p.2.1 < r.2.1 ∧ ∀ a ∈ r.2.2, a = p.1 ∨ a ∈ p.2.2)

private def orientCheck (E : Pairs) (R : List Row) (P : Pairs) : Prop :=
  (∀ e ∈ P, e.1 ≠ e.2 ∧ ¬ joins E e.1 e.2) ∧
  (∀ e ∈ P, ∀ f ∈ P, e.2 = f.1 → (e.1, f.2) ∈ P) ∧
  ∀ r ∈ R, ∀ s ∈ R, r.1 ≠ s.1 → joins E r.1 s.1 ∨ (r.1, s.1) ∈ P ∨ (s.1, r.1) ∈ P

private def check (i : TreewidthInstance) (c : Cert) : Prop :=
  WellFormed i ∧ (c.1.map Prod.fst).Nodup ∧ (∀ r ∈ c.1, r.1 < i.1) ∧
  (∀ e ∈ i.2.1, keyed c.1 e.1 ∧ keyed c.1 e.2) ∧
  (∀ r ∈ c.1, rowCheck i.2.2 i.2.1 c.1 r) ∧
  orientCheck i.2.1 c.1 c.2

/-! ### Soundness -/

private theorem sound {c : Cert} (h : check (n, E, k) c) :
    CocomparabilityWellFormed (n, E, k) ∧ TreewidthFeasible (n, E, k) := by
  classical
  obtain ⟨R, P⟩ := c
  obtain ⟨hwf, keys, bound, hcov, rows, hP₁, hP₂, hP₃⟩ := h
  dsimp only at keys bound hcov rows hP₁ hP₂ hP₃
  let G := Cslib.Complexity.Karp.edgeGraph n E
  let S (v : Fin n) : Prop := keyed R v.val
  have ends (u v : Fin n) (huv : G.Adj u v) : S u ∧ S v := by
    obtain ⟨-, he | he⟩ := (joins_iff u v).mpr huv
    · exact ⟨(hcov _ he).1, (hcov _ he).2⟩
    · exact ⟨(hcov _ he).2, (hcov _ he).1⟩
  have cov (v : Fin n) : ∃ r : Row, r.1 = v.val ∧ (S v → r ∈ R) ∧ (¬ S v → r.2.2 = []) := by
    by_cases hv : S v
    · obtain ⟨r, hr, hk⟩ := hv
      exact ⟨r, hk, fun _ => hr, fun h => (h ⟨r, hr, hk⟩).elim⟩
    · exact ⟨(v.val, 0, []), rfl, fun h => (hv h).elim, fun _ => rfl⟩
  choose row hkey hrow hempty using cov
  have fromRow (p : Row) (hp : p ∈ R) : ∃ v, S v ∧ row v = p := by
    let v : Fin n := ⟨p.1, bound p hp⟩
    have hv : S v := ⟨p, hp, rfl⟩
    exact ⟨v, hv, List.inj_on_of_nodup_map keys (hrow v hv) hp (hkey v)⟩
  refine ⟨⟨hwf, ?_⟩, ?_⟩
  · -- The certificate orders the keyed vertices. All unkeyed vertices are isolated;
    -- put them above the keyed ones, in increasing order.
    let r (u v : Fin n) : Prop :=
      (S u ∧ S v ∧ (u.val, v.val) ∈ P) ∨ (S u ∧ ¬ S v) ∨ (¬ S u ∧ ¬ S v ∧ u < v)
    have hirr (u : Fin n) : ¬ r u u := by
      rintro (⟨-, -, h⟩ | ⟨h, h'⟩ | ⟨-, -, h⟩)
      · exact (hP₁ _ h).1 rfl
      · exact h' h
      · exact lt_irrefl _ h
    have htrans (a b c : Fin n) (hab : r a b) (hbc : r b c) : r a c := by
      rcases hab with ⟨ha, hb, hab⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hab⟩ <;>
        rcases hbc with ⟨hb', hc, hbc⟩ | ⟨hb', hc⟩ | ⟨hb', hc, hbc⟩
      · exact Or.inl ⟨ha, hc, hP₂ _ hab _ hbc rfl⟩
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
      · exact absurd hb hb'
      · exact absurd hb' hb
      · exact absurd hb' hb
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
      · exact absurd hb' hb
      · exact absurd hb' hb
      · exact Or.inr (Or.inr ⟨ha, hc, hab.trans hbc⟩)
    refine ⟨r, { irrefl := hirr, trans := htrans }, fun u v => ?_⟩
    change Gᶜ.Adj u v ↔ _
    rw [SimpleGraph.compl_adj]
    by_cases hu : S u <;> by_cases hv : S v
    · have hpair : (u ≠ v ∧ ¬ G.Adj u v) ↔ (u.val, v.val) ∈ P ∨ (v.val, u.val) ∈ P := by
        rw [← joins_iff]
        constructor
        · rintro ⟨hne, hj⟩
          have h := hP₃ _ (hrow u hu) _ (hrow v hv)
          rw [hkey, hkey] at h
          exact (h (Fin.val_ne_of_ne hne)).resolve_left hj
        · rintro (h | h)
          · exact ⟨fun e => (hP₁ _ h).1 (congrArg Fin.val e), (hP₁ _ h).2⟩
          · exact ⟨fun e => (hP₁ _ h).1 (congrArg Fin.val e.symm),
              fun hj => (hP₁ _ h).2 (SimpleGraph.Adj.symm hj)⟩
      rw [hpair]
      simp only [r, hu, hv, not_true_eq_false, false_and, and_false, or_false, true_and]
    · have hne : u ≠ v := fun e => hv (e ▸ hu)
      exact ⟨fun _ => Or.inl (Or.inr (Or.inl ⟨hu, hv⟩)),
        fun _ => ⟨hne, fun h => hv (ends u v h).2⟩⟩
    · have hne : u ≠ v := fun e => hu (e ▸ hv)
      exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨hv, hu⟩)),
        fun _ => ⟨hne, fun h => hu (ends u v h).1⟩⟩
    · simp only [r, hu, hv, false_and, not_false_eq_true, true_and, false_or]
      constructor
      · rintro ⟨hne, -⟩
        exact lt_or_gt_of_ne hne
      · rintro (h | h)
        · exact ⟨ne_of_lt h, fun h' => hu (ends u v h').1⟩
        · exact ⟨ne_of_gt h, fun h' => hu (ends u v h').1⟩
  · let B (v : Fin n) := Finset.univ.filter fun w : Fin n => w.val ∈ (row v).2.2
    have mem (v w : Fin n) : w ∈ B v ↔ w.val ∈ (row v).2.2 := by simp [B]
    refine treewidthAtMost_of_rankedBags (fun v => (row v).2.1) B ?_ ?_ ?_
    · intro v
      have hs : (B v).map Fin.valEmbedding ⊆ (row v).2.2.toFinset := by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha
        exact List.mem_toFinset.mpr ((mem v w).mp hw)
      have hcard := Finset.card_le_card hs
      rw [Finset.card_map] at hcard
      refine hcard.trans ((List.toFinset_card_le _).trans ?_)
      by_cases hv : S v
      · exact (rows _ (hrow v hv)).1
      · simp [hempty v hv]
    · intro u v huv
      obtain ⟨hu, hv⟩ := ends u v huv
      have hs := (rows _ (hrow u hu)).2.1 _ (hrow v hv)
      rw [hkey, hkey] at hs
      exact (hs ((joins_iff u v).mpr huv)).imp (mem u v).mpr (mem v u).mpr
    · intro v
      by_cases hv : S v
      swap
      · left
        simp [B, hempty v hv]
      rcases (rows _ (hrow v hv)).2.2 with h0 | ⟨p, hp, hlt, hs⟩
      · left
        simp [B, List.length_eq_zero_iff.mp h0]
      obtain ⟨u, -, rfl⟩ := fromRow p hp
      refine Or.inr ⟨u, hlt, fun w hw => Finset.mem_insert.mpr ?_⟩
      exact (hs _ ((mem v w).mp hw)).imp (fun e => Fin.ext (e.trans (hkey u))) (mem u w).mpr

/-! ### Completeness -/

-- If a nonempty subset of S lies in the bag of w (including w), then it also lies in the
-- restricted bag of some vertex of S whose rank is at most that of w.
private theorem restrict_parent (d : Fin n → ℕ) (B : Fin n → Finset (Fin n))
    (S : Finset (Fin n)) (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p))
    (w : Fin n) (X : Finset (Fin n)) (hXS : X ⊆ S) (hX : X ⊆ insert w (B w)) :
    X = ∅ ∨ ∃ q ∈ S, d q ≤ d w ∧ X ⊆ insert q ((B q).filter (· ∈ S)) := by
  classical
  suffices H : ∀ m, ∀ w, d w = m → X ⊆ insert w (B w) →
      X = ∅ ∨ ∃ q ∈ S, d q ≤ d w ∧ X ⊆ insert q ((B q).filter (· ∈ S)) from H _ w rfl hX
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hm hX
  by_cases hwS : w ∈ S
  · refine Or.inr ⟨w, hwS, le_rfl, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp (hX hx) with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨h, hXS hx⟩))
  have hXB : X ⊆ B w := fun x hx => by
    rcases Finset.mem_insert.mp (hX hx) with h | h
    · exact absurd (h ▸ hXS hx) hwS
    · exact h
  rcases hp w with h0 | ⟨p, hlt, hsub⟩
  · exact Or.inl (Finset.subset_empty.mp (h0 ▸ hXB))
  · rcases ih (d p) (by omega) p rfl (hXB.trans hsub) with h | ⟨q, hq, hle, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, by omega, hs⟩

private theorem list_bound {α : Type} [BitstringEncoding α] {l : List α} {m B : ℕ}
    (hl : l.length ≤ m) (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ m * (2 * B + 1) :=
  (PolyRaw.length_encode_list_le l B h).trans (Nat.mul_le_mul_right _ hl)

private theorem complete (hw : CocomparabilityWellFormed (n, E, k))
    (hf : TreewidthFeasible (n, E, k)) :
    ∃ c : Cert, check (n, E, k) c ∧
      (bitEncode c).length ≤ 14 * ((bitEncode (n, E, k)).length + 1) ^ 3 := by
  classical
  let M := (bitEncode (n, E, k)).length
  have hM : 2 * E.length ≤ M ∧ n.size ≤ M := by
    simp only [M, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    have := PolyRaw.length_le_encode_list E
    omega
  have hsmall {a : ℕ} (ha : a ≤ n) : (bitEncode a).length ≤ M := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size ha).trans hM.2
  let G := Cslib.Complexity.Karp.edgeGraph n E
  obtain ⟨hwf, ord, hord, hcomp⟩ := hw
  have hcomp' (u v : Fin n) : (u ≠ v ∧ ¬ G.Adj u v) ↔ ord u v ∨ ord v u := by
    rw [← SimpleGraph.compl_adj]
    exact hcomp u v
  -- The endpoints of the input edges.
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ E, e.1 = v.val ∨ e.2 = v.val
  have hS (e : ℕ × ℕ) (he : e ∈ E) :
      (∃ v ∈ S, v.val = e.1) ∧ ∃ v ∈ S, v.val = e.2 := by
    have h := hwf.2 e he
    exact ⟨⟨⟨e.1, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩, rfl⟩,
      ⟨⟨e.2, h.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr rfl⟩, rfl⟩⟩
  have hScard : S.card ≤ 2 * E.length := by
    have hsub : S.map Fin.valEmbedding ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨-, e, he, h | h⟩ := Finset.mem_filter.mp hv
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
    have := Finset.card_le_card hsub
    rw [Finset.card_map] at this
    exact this.trans ((List.toFinset_card_le _).trans (by simp [two_mul]))
  -- Ranked bags, cut down to the endpoints.
  obtain ⟨d, B, hd, hsize, hedge, hpar⟩ := TreewidthAtMost.rankedBags hf
  let B' (v : Fin n) := (B v).filter (· ∈ S)
  let L (v : Fin n) := (B' v).toList.map Fin.val
  let row (v : Fin n) : Row := (v.val, d v, L v)
  let R := S.toList.map row
  have hR (v) (h : v ∈ S) : row v ∈ R := List.mem_map.mpr ⟨v, Finset.mem_toList.mpr h, rfl⟩
  have hSM := hScard.trans hM.1
  have hRlen : R.length ≤ M := by simpa only [R, List.length_map, Finset.length_toList] using hSM
  have listed (u v) (h : v ∈ B u) (hv : v ∈ S) : v.val ∈ L u :=
    List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨h, hv⟩), rfl⟩
  have unlisted (u : Fin n) (a : ℕ) (ha : a ∈ L u) : ∃ v ∈ B' u, v.val = a := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact ⟨v, Finset.mem_toList.mp hv, rfl⟩
  -- The orientation of the non-adjacent pairs of endpoints.
  let P : Pairs := ((S ×ˢ S).filter fun p => ord p.1 p.2).toList.map fun p => (p.1.val, p.2.val)
  have memP (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S) (h : ord u v) : (u.val, v.val) ∈ P :=
    List.mem_map.mpr ⟨(u, v), Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, h⟩), rfl⟩
  have ofP (e) (he : e ∈ P) : ∃ u ∈ S, ∃ v ∈ S, ord u v ∧ e = (u.val, v.val) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨hp, ho⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    exact ⟨p.1, hu, p.2, hv, ho, rfl⟩
  have hPlen : P.length ≤ M * M := by
    have h1 : P.length ≤ (S ×ˢ S).card := by
      simp only [P, List.length_map, Finset.length_toList]
      exact Finset.card_filter_le _ _
    rw [Finset.card_product] at h1
    exact h1.trans (Nat.mul_le_mul hSM hSM)
  refine ⟨(R, P), ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- The rows have distinct labels.
    change (R.map Prod.fst).Nodup
    rw [List.map_map]
    exact S.nodup_toList.map Fin.val_injective
  · intro s hs
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
    exact v.isLt
  · -- Every endpoint has a row.
    intro e he
    obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hS e he
    exact ⟨⟨row u, hR u hu, hu'⟩, ⟨row v, hR v hv, hv'⟩⟩
  · -- The rows.
    intro s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    have hu : u ∈ S := Finset.mem_toList.mp hu
    refine ⟨?_, ?_, ?_⟩
    · change (L u).length ≤ k
      simp only [L, List.length_map, Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (hsize u)
    · intro t ht hj
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      have hv : v ∈ S := Finset.mem_toList.mp hv
      exact (hedge u v ((joins_iff u v).mp hj)).imp (fun h => listed u v h hv)
        (fun h => listed v u h hu)
    · rcases hpar u with h0 | ⟨p, hlt, hsub⟩
      · left
        simp [row, L, B', h0]
      have hsub' : B' u ⊆ insert p (B p) := (Finset.filter_subset _ _).trans hsub
      rcases restrict_parent d B S hpar p (B' u) (fun v hv => (Finset.mem_filter.mp hv).2)
          hsub' with h0 | ⟨q, hq, hle, hs⟩
      · left
        simp [row, L, h0]
      refine Or.inr ⟨row q, hR q hq, by change d q < d u; omega, fun a ha => ?_⟩
      obtain ⟨v, hv, rfl⟩ := unlisted u a ha
      rcases Finset.mem_insert.mp (hs hv) with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr h, rfl⟩)
  · -- The orientation is irreflexive and avoids edges.
    intro e he
    obtain ⟨u, -, v, -, ho, rfl⟩ := ofP e he
    have hne : u ≠ v := fun h => (hord.irrefl u) (h ▸ ho)
    have h := (hcomp' u v).mpr (Or.inl ho)
    exact ⟨Fin.val_ne_of_ne hne, fun hj => h.2 ((joins_iff u v).mp hj)⟩
  · -- The orientation is transitive.
    intro e he f hf hef
    obtain ⟨u, hu, v, -, huv, rfl⟩ := ofP e he
    obtain ⟨v', -, w, hw, hvw, rfl⟩ := ofP f hf
    have : v = v' := Fin.ext hef
    subst this
    exact memP u w hu hw (hord.trans _ _ _ huv hvw)
  · -- Every non-adjacent pair of endpoints is oriented.
    intro s hs t ht hne
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    have hu : u ∈ S := Finset.mem_toList.mp hu
    have hv : v ∈ S := Finset.mem_toList.mp hv
    by_cases hj : joins E u v
    · exact Or.inl hj
    have hne : u ≠ v := fun h => hne (congrArg Fin.val h)
    rcases (hcomp' u v).mp ⟨hne, fun h => hj ((joins_iff u v).mpr h)⟩ with h | h
    · exact Or.inr (Or.inl (memP u v hu hv h))
    · exact Or.inr (Or.inr (memP v u hv hu h))
  · -- Encoding length of the rows and orientation constructed above.
    have hR' : (bitEncode R).length ≤
        M * (2 * (2 * M + 1 + (2 * M + 1 + M * (2 * M + 1))) + 1) := by
      refine list_bound hRlen fun s hs => ?_
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
      simp only [row, PolyRaw.length_encode_prod]
      gcongr
      · exact hsmall v.isLt.le
      · exact hsmall (hd v)
      refine list_bound ?_ ?_
      · simp only [L, List.length_map, Finset.length_toList]
        exact (Finset.card_le_card fun w hw => (Finset.mem_filter.mp hw).2).trans hSM
      · intro a ha
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
        exact hsmall w.isLt.le
    have hP' : (bitEncode P).length ≤ M * M * (2 * (2 * M + 1 + M) + 1) := by
      refine list_bound hPlen fun e he => ?_
      obtain ⟨u, -, v, -, -, rfl⟩ := ofP e he
      rw [PolyRaw.length_encode_prod]
      gcongr
      · exact hsmall u.isLt.le
      · exact hsmall v.isLt.le
    rw [PolyRaw.length_encode_prod]
    refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hR') 1) hP').trans ?_
    change _ ≤ 14 * (M + 1) ^ 3
    ring_nf
    omega

/-! ### Polynomial-time check -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem checkPoly :
    PolyRaw (fun z : TreewidthInstance × Cert => decide (check z.1 z.2)) := by
  -- Convert bounded quantifiers before rewriting the remaining implications.
  simp only [check, WellFormed, keyed, rowCheck, orientCheck, joins, SimpleGraph.fromRel_adj,
    ne_eq, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem, List.decide_exists_mem]
  simp only [imp_iff_not_or, Bool.decide_or, Bool.decide_and, decide_not]
  fun_prop

/-- **TREEWIDTH OF COCOMPARABILITY GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem treewidthCocomparability_mem_NP :
    treewidthCocomparabilityDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  have cr := polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list cn))
  have dr := polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dn))
  refine mem_NP_of_polyRaw (P := fun i => CocomparabilityWellFormed i ∧ TreewidthFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod (polyCanonical_list cr) ce)
    (polyDecodable_prod (polyDecodable_list dr) de)
    (fun x => ?_) checkPoly (fun ⟨n, E, k⟩ c h => sound (of_decide_eq_true h))
    (Polynomial.C 14 * (Polynomial.X + 1) ^ 3) (fun ⟨n, E, k⟩ hg => ?_)
  · cases hx : bitDecode (α := TreewidthInstance) x <;> simp [treewidthCocomparabilityDec, hx]
  · obtain ⟨c, hc, hlen⟩ := complete hg.1 hg.2
    exact ⟨c, decide_eq_true hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability
