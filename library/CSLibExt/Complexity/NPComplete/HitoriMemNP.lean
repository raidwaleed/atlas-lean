/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HitoriDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# HITORI belongs to NP

The certificate gives the dimensions and a list of triples `(row, column, level)`. Level zero
marks a shaded cell. A unique cell has level one, and each higher level must have a positive
lower neighbour. Thus paths to the root certify connectivity. Conversely, distances in the
unshaded region, shifted by one, give levels bounded by the number of cells.

Rather than generating indices in the verifier, we require the list to contain the origin and
to be closed under steps down and right within the rectangle. Repeated coordinates must agree.
The verifier checks these conditions on the decoded grid and certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Hitori

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Certificate := ℕ × ℕ × List Entry

private abbrev Same (a b : Entry) := a.1 = b.1 ∧ a.2.1 = b.2.1

private abbrev Near (a b : Entry) :=
  ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2.1 = b.2.1) ∨
  ((a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1) ∧ a.1 = b.1)

private def number (i : HitoriInstance) (e : Entry) : ℕ := (i.getD e.1 []).getD e.2.1 0

-- The last two implications are the uniqueness and separation rules.
private abbrev Compatible (a b : Entry) (u v : ℕ) :=
  (Same a b → a.2.2 = b.2.2) ∧
  (a.2.2 = 1 ∧ b.2.2 = 1 → Same a b) ∧
  (¬Same a b ∧ (a.1 = b.1 ∨ a.2.1 = b.2.1) ∧ u = v → a.2.2 = 0 ∨ b.2.2 = 0) ∧
  (Near a b → ¬(a.2.2 = 0 ∧ b.2.2 = 0))

private abbrev Valid (i : HitoriInstance) (m n : ℕ) (L : List Entry) : Prop :=
  i.length = m ∧ (∀ row ∈ i, row.length = n) ∧
  (∃ e ∈ L, e.1 = 0 ∧ e.2.1 = 0) ∧ (∃ e ∈ L, e.2.2 = 1) ∧
  ∀ e ∈ L, (e.1 < m ∧ e.2.1 < n) ∧
    (e.1 + 1 = m ∨ ∃ f ∈ L, e.1 + 1 = f.1 ∧ e.2.1 = f.2.1) ∧
    (e.2.1 + 1 = n ∨ ∃ f ∈ L, e.2.1 + 1 = f.2.1 ∧ e.1 = f.1) ∧
    (e.2.2 = 0 ∨ e.2.2 = 1 ∨ ∃ f ∈ L, Near e f ∧ 0 < f.2.2 ∧ f.2.2 < e.2.2) ∧
    ∀ f ∈ L, Compatible e f (number i e) (number i f)

private def recordCell {i : HitoriInstance} (x : Cell i) (d : ℕ) : Entry := (x.1, x.2, d)

private theorem near_iff {i : HitoriInstance} {x y : Cell i} {d k : ℕ} :
    Near (recordCell x d) (recordCell y k) ↔ (Grid i).Adj x y := by
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Near, recordCell,
    Fin.ext_iff]

private theorem same_iff {i : HitoriInstance} {x y : Cell i} {d k : ℕ} :
    Same (recordCell x d) (recordCell y k) ↔ x = y := by
  simp only [Same, recordCell, Prod.ext_iff, Fin.ext_iff]

private theorem covers {i : HitoriInstance} {m n : ℕ} {L : List Entry} (h : Valid i m n L)
    (r c : ℕ) (hr : r < m) (hc : c < n) : ∃ d, (r, c, d) ∈ L := by
  obtain ⟨-, -, ⟨⟨a, b, d⟩, he, ha, hb⟩, -, hall⟩ := h
  change a = 0 at ha
  change b = 0 at hb
  subst a b
  induction c with
  | zero =>
    induction r with
    | zero => exact ⟨d, he⟩
    | succ r ih =>
      obtain ⟨k, hk⟩ := ih (by omega)
      rcases (hall _ hk).2.1 with hlast | ⟨⟨x, y, z⟩, hf, hx, hy⟩
      · exact absurd hlast (Nat.ne_of_lt hr)
      · exact ⟨z, by simpa only [show r + 1 = x from hx, show 0 = y from hy] using hf⟩
  | succ c ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    rcases (hall _ hk).2.2.1 with hlast | ⟨⟨x, y, z⟩, hf, hy, hx⟩
    · exact absurd hlast (Nat.ne_of_lt hc)
    · exact ⟨z, by simpa only [show r = x from hx, show c + 1 = y from hy] using hf⟩

private theorem sound {i : HitoriInstance} {m n : ℕ} {L : List Entry} (h : Valid i m n L) :
    WellFormed i ∧ HitoriFeasible i := by
  classical
  have hc := covers h
  obtain ⟨hm, hn, -, ⟨a, ha, ha₁⟩, hall⟩ := h
  have hm₀ : 0 < i.length := hm.symm ▸ Nat.zero_lt_of_lt (hall _ ha).1.1
  have hn' : cols i = n := by
    apply hn
    cases i with
    | nil => exact False.elim (Nat.lt_irrefl 0 hm₀)
    | cons => exact List.mem_cons_self
  have hn₀ : 0 < cols i := hn'.symm ▸ Nat.zero_lt_of_lt (hall _ ha).1.2
  subst m n
  have hcover : ∀ x : Cell i, ∃ d, recordCell x d ∈ L :=
    fun x => hc _ _ x.1.isLt x.2.isLt
  choose level hlevel using hcover
  have hpair (x y : Cell i) := (hall _ (hlevel x)).2.2.2.2 _ (hlevel y)
  have liftEntry (e : Entry) (he : e ∈ L) : ∃ x : Cell i, recordCell x (level x) = e := by
    let x : Cell i := (⟨e.1, (hall _ he).1.1⟩, ⟨e.2.1, (hall _ he).1.2⟩)
    have hd : level x = e.2.2 := (hall _ (hlevel x)).2.2.2.2 _ he |>.1 ⟨rfl, rfl⟩
    exact ⟨x, by rw [hd]; rfl⟩
  let s (x : Cell i) := decide (level x = 0)
  refine ⟨⟨hm₀, hn₀, hn⟩, s, ?_, ?_, ?_⟩
  · intro x y hne hline heq
    simp only [s, decide_eq_true_eq]
    exact (hpair x y).2.2.1 ⟨mt same_iff.mp hne, hline.imp (congrArg Fin.val)
      (congrArg Fin.val), heq⟩
  · intro x y hadj
    simp only [s, decide_eq_true_eq]
    exact (hpair x y).2.2.2 (near_iff.mpr hadj)
  · obtain ⟨r, hr⟩ := liftEntry a ha
    have hr₁ : level r = 1 := congrArg (fun e : Entry => e.2.2) hr |>.trans ha₁
    let S := {x : Cell i | s x = false}
    let root : S := ⟨r, by simp [S, s, hr₁]⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨root, ?_⟩
    intro x
    induction x using WellFounded.induction (measure (fun x : S => level x.val)).wf with
    | h x ih =>
      rcases (hall _ (hlevel x.val)).2.2.2.1 with hz | ho | ⟨f, hf, hadj, hp, hl⟩
      · have hx : s x.val = false := x.property
        simp [s, show level x.val = 0 from hz] at hx
      · have hx : x = root := Subtype.ext (same_iff.mp ((hpair x.val r).2.1 ⟨ho, hr₁⟩))
        rw [hx]
      · obtain ⟨y, rfl⟩ := liftEntry f hf
        let z : S := ⟨y, by simp [S, s, Nat.ne_of_gt (show 0 < level y from hp)]⟩
        have hy : ((Grid i).induce S).Adj x z := near_iff.mp hadj
        exact (ih z hl).trans hy.symm.reachable

private theorem complete {i : HitoriInstance} (hw : WellFormed i) {s : Cell i → Bool}
    (hs : Solves i s) : ∃ L, Valid i (rows i) (cols i) L ∧ L.length = rows i * cols i ∧
      ∀ e ∈ L, e.2.2 ≤ rows i * cols i := by
  classical
  let S := {x : Cell i | s x = false}
  let G := (Grid i).induce S
  have conn : G.Connected := hs.2.2
  obtain ⟨r⟩ := conn.nonempty
  let d (x : Cell i) := if h : s x = false then G.dist r ⟨x, h⟩ + 1 else 0
  have hd (x : S) : d x.val = G.dist r x + 1 := by simp [d, show s x.val = false from x.2]
  have hz (x : Cell i) : d x = 0 ↔ s x = true := by simp [d]
  have ho (x : Cell i) (h : d x = 1) : r.val = x := by
    have hx : s x = false := by
      apply Bool.eq_false_iff.mpr
      exact mt (hz x).mpr (by rw [h]; decide)
    rw [hd ⟨x, hx⟩] at h
    exact congrArg Subtype.val (conn.dist_eq_zero_iff.mp (Nat.succ.inj h))
  let E (x : Cell i) := recordCell x (d x)
  let L := (Finset.univ : Finset (Cell i)).toList.map E
  have hmem (x : Cell i) : E x ∈ L := List.mem_map_of_mem (by simp)
  have hex (e : Entry) (he : e ∈ L) : ∃ x, E x = e := by
    obtain ⟨x, -, hx⟩ := List.mem_map.mp he
    exact ⟨x, hx⟩
  refine ⟨L, ⟨rfl, hw.2.2, ⟨_, hmem (⟨0, hw.1⟩, ⟨0, hw.2.1⟩), rfl, rfl⟩,
    ⟨_, hmem r.val, show d r.val = 1 by simp [hd]⟩, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨x, rfl⟩ := hex e he
    refine ⟨⟨x.1.isLt, x.2.isLt⟩, ?_, ?_, ?_, ?_⟩
    · rcases (Nat.succ_le_of_lt x.1.isLt).eq_or_lt with ht | ht
      · exact Or.inl ht
      · exact Or.inr ⟨_, hmem (⟨_, ht⟩, x.2), rfl, rfl⟩
    · rcases (Nat.succ_le_of_lt x.2.isLt).eq_or_lt with ht | ht
      · exact Or.inl ht
      · exact Or.inr ⟨_, hmem (x.1, ⟨_, ht⟩), rfl, rfl⟩
    · by_cases hx : s x = false
      · let v : S := ⟨x, hx⟩
        right
        by_cases hv : v = r
        · left
          change d v.val = 1
          rw [hv, hd, SimpleGraph.dist_self]
        · obtain ⟨p, ha, hp⟩ := SimpleGraph.exists_parent conn hv
          right
          refine ⟨_, hmem p.val, near_iff.mpr ha, ?_⟩
          change 0 < d p.val ∧ d p.val < d v.val
          rw [hd, hd, ← hp]
          omega
      · exact Or.inl ((hz x).mpr (Bool.eq_true_of_not_eq_false hx))
    · intro f hf
      obtain ⟨y, rfl⟩ := hex f hf
      refine ⟨fun h => congrArg d (same_iff.mp h), fun h => ?_, ?_, ?_⟩
      · exact same_iff.mpr ((ho x h.1).symm.trans (ho y h.2))
      · rintro ⟨hne, hl, heq⟩
        exact (hs.1 x y (mt same_iff.mpr hne) (hl.imp Fin.ext Fin.ext) heq).imp
          (hz x).mpr (hz y).mpr
      · exact fun ha h => hs.2.1 x y (near_iff.mp ha) ⟨(hz x).mp h.1, (hz y).mp h.2⟩
  · simp [L, Cell]
  · intro e he
    obtain ⟨x, rfl⟩ := hex e he
    change d x ≤ _
    by_cases hx : s x = false
    · let v : S := ⟨x, hx⟩
      obtain ⟨p, hp, hl⟩ := (conn.preconnected r v).exists_path_of_dist
      have hcard := Fintype.card_le_of_injective (fun z : S => z.val) Subtype.val_injective
      change d v.val ≤ _
      rw [hd, ← hl]
      exact (Nat.succ_le_of_lt hp.length_lt).trans (by simpa [Cell] using hcard)
    · simp [d, hx]

/-! ### Checking the decoded certificate -/

private theorem polyValid : PolyRaw (fun z : HitoriInstance × Certificate =>
    decide (Valid z.1 z.2.1 z.2.2.1 z.2.2.2)) := by
  -- Turn bounded quantifiers into list tests before rewriting implications.
  simp only [Valid, Compatible, Bool.decide_and, Bool.decide_or, List.decide_forall_mem,
    List.decide_exists_mem]
  simp only [Same, Near, number, imp_iff_not_or, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-! ### Certificate length and membership -/

private theorem certificate_bound {x : List Bool} {i : HitoriInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {L : List Entry} (hv : Valid i (rows i) (cols i) L)
    (hlen : L.length = rows i * cols i) (hd : ∀ e ∈ L, e.2.2 ≤ rows i * cols i) :
    (bitEncode (rows i, cols i, L)).length ≤ 4 * x.length + 2 + x.length * (10 * x.length + 5) := by
  -- Each cell consumes at least a frame terminator, even if its value is zero.
  have hcells : rows i * cols i ≤ x.length := by
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
    rw [List.map_congr_left (g := fun _ => cols i) hw.2.2] at h
    simpa [rows, smul_eq_mul] using h
  have hm : rows i ≤ x.length := (decoded_list_length_le hx)
  have hn : cols i ≤ x.length := (Nat.le_mul_of_pos_left _ hw.1).trans hcells
  have hs {k : ℕ} (hk : k ≤ x.length) : k.size ≤ x.length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk
  have hentry : ∀ e ∈ L, (bitEncode e).length ≤ 5 * x.length + 2 := by
    intro e he
    obtain ⟨hr, hc⟩ := (hv.2.2.2.2 e he).1
    have h₁ := hs (hr.le.trans hm)
    have h₂ := hs (hc.le.trans hn)
    have h₃ := hs ((hd e he).trans hcells)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hlist : (bitEncode L).length ≤ x.length * (10 * x.length + 5) :=
    (PolyRaw.length_encode_list_le L _ hentry).trans
      (Nat.mul_le_mul (hlen.le.trans hcells) (by omega))
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have := hs hm
  have := hs hn
  omega

/-- **HITORI belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem hitori_mem_NP : hitoriDec ∈ Cslib.Complexity.NP := by
  have hc : PolyCanonical Entry := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd : PolyDecodable Entry := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HitoriFeasible i)
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list hc)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list hd)))
    ?_ polyValid ?_ (Polynomial.C 4 * Polynomial.X + Polynomial.C 2 +
      Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) ?_
  · intro x
    cases hx : bitDecode (α := HitoriInstance) x <;> simp [hitoriDec, hx]
  · intro i b h
    exact sound (of_decide_eq_true h)
  · rintro i ⟨hw, s, hs⟩
    obtain ⟨L, hv, hlen, hlevel⟩ := complete hw hs
    refine ⟨(rows i, cols i, L), decide_eq_true hv, ?_⟩
    simpa using certificate_bound (bitDecode_bitEncode i) hw hv hlen hlevel

end MetaMathlibExt.Complexity.NPComplete.Hitori
