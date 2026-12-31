/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MacroDataCompressionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.Preimage
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix

/-!
# Internal macro data compression with fixed pointer cost belongs to NP

Partition the output into the nonempty expansions of the compressed symbols. Every chunk
of length greater than one is the concatenation of at least two consecutive chunks: follow
single-child expansions down the finite derivation until they branch. Conversely, such a
partition gives a dictionary, since each child of a branching expansion is strictly shorter.
This avoids putting a potentially very long derivation of empty strings in the certificate.

The verifier checks a split into prefix, middle and suffix for each nonsingleton chunk.
It compares each nonsingleton row length with the binary pointer cost and the total number
of frames with the budget. Using the literal word when the budget covers it bounds this total
by the word length, independently of the pointer cost.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost

open ExternalMacroDataCompression InternalMacroDataCompression Relation

private abbrev Chunks := List (List ℕ)

private def Valid (D : Chunks) (w : List ℕ) : Prop :=
  w.length = 1 ∨ ∃ M : Chunks, M <:+: D ∧ 1 < M.length ∧ M.flatten = w

private def price (h : ℕ) (w : List ℕ) := if w.length = 1 then 1 else h

private def cost (h : ℕ) (D : Chunks) := (D.map (price h)).sum

/-! ### Extracting a partition from a successful derivation -/

private inductive Yields (σ : ℕ → List MacroSymbol) : MacroSymbol → List ℕ → Prop
  | letter (a : ℕ) : Yields σ (.inl a) [a]
  | pointer (p : ℕ) (f : MacroSymbol → List ℕ) (hf : ∀ c ∈ σ p, Yields σ c (f c)) :
      Yields σ (.inr p) ((σ p).flatMap f)

variable {σ : ℕ → List MacroSymbol} {c : MacroSymbol} {w : List ℕ}

private theorem unique_yield (hy : Yields σ c w) {v : List ℕ} (hv : Yields σ c v) : w = v := by
  induction hy generalizing v with
  | letter => cases hv; rfl
  | pointer p f _ ih =>
    cases hv with
    | pointer _ g hg => exact List.flatMap_congr fun b hb => ih b hb (hg b hb)

private noncomputable def value (σ : ℕ → List MacroSymbol) (c : MacroSymbol) : List ℕ := by
  classical
  exact if h : ∃ w, Yields σ c w then h.choose else []

private theorem value_eq (hy : Yields σ c w) : value σ c = w := by
  have h : ∃ v, Yields σ c v := ⟨w, hy⟩
  rw [value, dite_eq_left h]
  exact unique_yield h.choose_spec hy

private theorem read_back {C : List MacroSymbol} {s : List ℕ}
    (hr : ReflTransGen (ReplaceStep σ) C (s.map Sum.inl)) :
    (∀ a ∈ C, Yields σ a (value σ a)) ∧ C.flatMap (value σ) = s := by
  induction hr using ReflTransGen.head_induction_on with
  | refl =>
    constructor
    · intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      rw [value_eq (Yields.letter (σ := σ) b)]
      exact .letter b
    · induction s with
      | nil => rfl
      | cons a s ih => rw [List.map_cons, List.flatMap_cons, value_eq (Yields.letter a), ih]; rfl
  | head step _ ih =>
    obtain ⟨x, y, p, rfl, rfl⟩ := step
    obtain ⟨hall, he⟩ := ih
    have hp := Yields.pointer (σ := σ) p (value σ) (fun a ha => hall a (by simp [ha]))
    constructor
    · intro a ha
      simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | rfl | ha
      · exact hall a (by simp [ha])
      · rw [value_eq hp]; exact hp
      · exact hall a (by simp [ha])
    · simpa only [List.flatMap_append, List.flatMap_cons, value_eq hp, List.append_assoc] using he

private def keep (w : List ℕ) : Chunks := if w = [] then [] else [w]

private theorem mem_keep {v : List ℕ} : v ∈ keep w ↔ w ≠ [] ∧ v = w := by
  by_cases h : w = [] <;> simp [keep, h]

private noncomputable def partitionOf (σ : ℕ → List MacroSymbol) (C : List MacroSymbol) : Chunks :=
  C.flatMap (fun a => keep (value σ a))

private theorem flatten_partition (σ : ℕ → List MacroSymbol) (C : List MacroSymbol) :
    (partitionOf σ C).flatten = C.flatMap (value σ) := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    have he : (keep (value σ a)).flatten = value σ a := by
      by_cases h : value σ a = [] <;> simp [keep, h]
    rw [partitionOf, List.flatMap_cons, List.flatten_append, he, List.flatMap_cons, ← ih]
    rfl

private theorem valid_yield {C : List MacroSymbol}
    (hsub : ∀ p, Sum.inr p ∈ C → σ p <:+: C) (hy : Yields σ c w) (hc : c ∈ C)
    (hne : w ≠ []) : Valid (partitionOf σ C) w := by
  induction hy with
  | letter => exact Or.inl rfl
  | pointer p f hf ih =>
    have hin := hsub p hc
    have he : (partitionOf σ (σ p)).flatten = (σ p).flatMap f := by
      rw [flatten_partition]
      exact List.flatMap_congr fun b hb => value_eq (hf b hb)
    by_cases hlen : 1 < (partitionOf σ (σ p)).length
    · exact Or.inr ⟨_, hin.flatMap _, hlen, he⟩
    cases hM : partitionOf σ (σ p) with
    | nil => rw [hM] at he; exact (hne he.symm).elim
    | cons a l =>
      rw [hM, List.length_cons] at hlen
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      have ha : a ∈ partitionOf σ (σ p) := by simp [hM]
      obtain ⟨b, hb, hb'⟩ := List.mem_flatMap.mp ha
      obtain ⟨_, hab⟩ := mem_keep.mp hb'
      rw [hM, List.flatten_cons, List.flatten_nil, List.append_nil, hab, value_eq (hf b hb)] at he
      rw [← he] at hne ⊢
      exact ih b hb (hin.subset hb) hne

private theorem cost_partition (h : ℕ) (hh : 0 < h) (σ : ℕ → List MacroSymbol)
    (C : List MacroSymbol) : cost h (partitionOf σ C) ≤ C.length + (h - 1) * pointerCount C := by
  induction C with
  | nil => simp [partitionOf, cost]
  | cons a C ih =>
    have he : cost h (partitionOf σ (a :: C)) =
        cost h (keep (value σ a)) + cost h (partitionOf σ C) := by
      simp [cost, partitionOf]
    rw [he, List.length_cons, pointerCount, List.countP_cons, Nat.mul_add]
    unfold pointerCount at ih
    cases a with
    | inl a => simp [value_eq (Yields.letter a), cost, keep, price] at ih ⊢; omega
    | inr p =>
      have hl : cost h (keep (value σ (.inr p))) ≤ h := by
        unfold keep cost price
        split <;> simp
        split <;> omega
      simp only [Sum.isRight_inr, ↓reduceIte, Nat.mul_one]
      omega

/-! ### Reconstructing the compressed word and dictionary -/

private def Normal (D : Chunks) := ∀ w ∈ D, w ≠ [] ∧ Valid D w

private theorem extract_chunks {h k B : ℕ} {s : List ℕ} (hh : 0 < h)
    (hf : InternalMacroDataCompressionFeasible (k, s, h, B)) :
    ∃ D : Chunks, D.flatten = s ∧ cost h D ≤ B ∧ Normal D := by
  obtain ⟨C, ho, hb, σ, hs, hr⟩ := hf
  obtain ⟨hy, he⟩ := read_back hr
  refine ⟨partitionOf σ C, (flatten_partition σ C).trans he,
    (cost_partition h hh σ C).trans hb, ?_⟩
  intro v hv
  obtain ⟨a, ha, hav⟩ := List.mem_flatMap.mp hv
  obtain ⟨hn, rfl⟩ := mem_keep.mp hav
  exact ⟨hn, valid_yield (fun p hp => hs p (ho _ hp)) (hy a ha) ha hn⟩

private theorem chunks_le {D : Chunks} (hne : ∀ v ∈ D, v ≠ []) :
    D.length ≤ D.flatten.length := by
  induction D with
  | nil => exact le_rfl
  | cons v D ih =>
    have := ih fun u hu => hne u (by simp [hu])
    have := List.length_pos_iff.mpr (hne v (by simp))
    rw [List.length_cons, List.flatten_cons, List.length_append]
    omega

private theorem child_shorter {M : Chunks} (hne : ∀ v ∈ M, v ≠ [])
    (hl : 1 < M.length) (hw : w ∈ M) : w.length < M.flatten.length := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hw
  have ha := chunks_le (D := a) fun v hv => hne v (by simp [hv])
  have hb := chunks_le (D := b) fun v hv => hne v (by simp [hv])
  simp only [List.flatten_append, List.flatten_cons, List.length_append, List.length_cons] at hl ⊢
  omega

private def symbol (D : Chunks) (w : List ℕ) : MacroSymbol :=
  if w.length = 1 then .inl (w.headD 0) else .inr (D.idxOf w)

private theorem symbol_cost (D M : Chunks) {h : ℕ} (hh : 0 < h) :
    (M.map (symbol D)).length + (h - 1) * pointerCount (M.map (symbol D)) = cost h M := by
  induction M with
  | nil => simp [cost, pointerCount]
  | cons v M ih =>
    unfold pointerCount cost at ih ⊢
    rw [List.map_cons, List.countP_cons, Nat.mul_add, List.length_cons, List.map_cons,
      List.sum_cons]
    unfold symbol price at *
    by_cases hv : v.length = 1 <;> simp only [hv, ↓reduceIte, Sum.isRight_inl,
      Sum.isRight_inr, Bool.false_eq_true, Nat.mul_zero, Nat.mul_one] <;> omega

private theorem expand_append {a b u v : List MacroSymbol}
    (ha : ReflTransGen (ReplaceStep σ) a u) (hb : ReflTransGen (ReplaceStep σ) b v) :
    ReflTransGen (ReplaceStep σ) (a ++ b) (u ++ v) := by
  refine ReflTransGen.trans (b := u ++ b) ?_ ?_
  · refine ReflTransGen.lift (r := ReplaceStep σ) (p := ReplaceStep σ) (· ++ b) ?_ a u ha
    rintro _ _ ⟨x, y, p, rfl, rfl⟩
    exact ⟨x, y ++ b, p, by simp, by simp⟩
  · refine ReflTransGen.lift (r := ReplaceStep σ) (p := ReplaceStep σ) (u ++ ·) ?_ b v hb
    rintro _ _ ⟨x, y, p, rfl, rfl⟩
    exact ⟨u ++ x, y, p, by simp, by simp⟩

private theorem expand_list {D M : Chunks} (he : ∀ v ∈ M,
    ReflTransGen (ReplaceStep σ) [symbol D v] (v.map Sum.inl)) :
    ReflTransGen (ReplaceStep σ) (M.map (symbol D)) (M.flatten.map Sum.inl) := by
  induction M with
  | nil => exact .refl
  | cons v M ih =>
    rw [List.flatten_cons, List.map_append]
    exact expand_append (he v (by simp)) (ih fun u hu => he u (by simp [hu]))

private theorem reconstruct {h k B : ℕ} {D : Chunks} (hh : 0 < h)
    (ho : ∀ a ∈ D.flatten, a < k) (hb : cost h D ≤ B) (hn : Normal D) :
    InternalMacroDataCompressionFeasible (k, D.flatten, h, B) := by
  classical
  have parts (v : List ℕ) : ∃ M : Chunks, M <:+: D ∧
      (v ∈ D → v.length ≠ 1 → 1 < M.length ∧ M.flatten = v) := by
    by_cases hv : v ∈ D ∧ v.length ≠ 1
    · obtain ⟨M, hm, he⟩ := (hn v hv.1).2.resolve_left hv.2
      exact ⟨M, hm, fun _ _ => he⟩
    · exact ⟨[], by simp, fun h₁ h₂ => (hv ⟨h₁, h₂⟩).elim⟩
  choose parts hp using parts
  let σ := fun p : ℕ => (parts (D[p]?.getD [])).map (symbol D)
  refine ⟨D.map (symbol D), ?_, (symbol_cost D D hh).le.trans hb, σ,
    fun p _ => (hp _).1.map (symbol D), expand_list ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    unfold symbol
    split
    · have hm : v.headD 0 ∈ v := by
        cases v with
        | nil => exact ((hn [] hv).1 rfl).elim
        | cons => simp
      exact ho _ (List.mem_flatten.mpr ⟨v, hv, hm⟩)
    · exact (List.idxOf_lt_length_iff.mpr hv).trans_le (chunks_le fun u hu => (hn u hu).1)
  · intro v hv
    induction v using WellFounded.induction (measure List.length).wf with
    | h v ih =>
      by_cases hl : v.length = 1
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
        exact .refl
      obtain ⟨hi, he⟩ := (hp v).2 hv hl
      have hm := (hp v).1
      have step : ReplaceStep σ [symbol D v] ((parts v).map (symbol D)) := by
        refine ⟨[], [], D.idxOf v, by simp [symbol, hl], ?_⟩
        simp [σ, List.getElem?_idxOf hv]
      refine ReflTransGen.head step ?_
      rw [← congrArg (List.map (Sum.inl : ℕ → MacroSymbol)) he]
      apply expand_list
      intro u hu
      have hlt := child_shorter (fun a ha => (hn a (hm.subset ha)).1) hi hu
      rw [he] at hlt
      exact ih u hlt (hm.subset hu)

/-! ### Certificate and its length -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private abbrev Split := Chunks × Chunks × Chunks
private abbrev Rows := List (List Split)
private abbrev Cert := Chunks × Rows
private abbrev Input := InternalMacroDataCompressionFixedPointerCostInstance

private def Explains (D : Chunks) (v : List ℕ) (t : Split) : Prop :=
  t.1 ++ t.2.1 ++ t.2.2 = D ∧ 1 < t.2.1.length ∧ t.2.1.flatten = v

private def Row (h : ℕ) (D : Chunks) (v : List ℕ) (r : List Split) : Prop :=
  (v.length = 1 ∧ r.length = 1) ∨
    (1 < v.length ∧ r.length = h ∧ ∃ t ∈ r, Explains D v t)

private def Accepts (h : ℕ) (i : Input) (z : Cert) : Prop :=
  (∀ a ∈ i.2.1, a < i.1) ∧ 0 < i.2.2 ∧ z.1.flatten = i.2.1 ∧
  z.2.flatten.length ≤ i.2.2 ∧ List.Forall₂ (Row h z.1) z.1 z.2

private theorem rows_sound {h : ℕ} {D M : Chunks} {R : Rows}
    (hr : List.Forall₂ (Row h D) M R) :
    cost h M = R.flatten.length ∧ ∀ v ∈ M, v ≠ [] ∧ Valid D v := by
  induction hr with
  | nil => exact ⟨rfl, by simp⟩
  | @cons v r M R hv _ ih =>
    have hrow : price h v = r.length ∧ v ≠ [] ∧ Valid D v := by
      rcases hv with ⟨hv, hr⟩ | ⟨hv, hr, ⟨l, m, u⟩, _, he, hl, hm⟩
      · exact ⟨by simp [price, hv, hr], by rintro rfl; simp at hv, Or.inl hv⟩
      · have hne : v.length ≠ 1 := by omega
        exact ⟨by simp [price, hne, hr], by rintro rfl; simp at hv,
          Or.inr ⟨m, ⟨l, u, he⟩, hl, hm⟩⟩
    constructor
    · change price h v + cost h M = _
      rw [hrow.1, ih.1, List.flatten_cons, List.length_append]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hrow.2
      · exact ih.2 a ha

private theorem sound {h : ℕ} {i : Input} {z : Cert} (hh : 0 < h) (ha : Accepts h i z) :
    WellFormed (withCost h i) ∧ InternalMacroDataCompressionFeasible (withCost h i) := by
  obtain ⟨k, s, B⟩ := i
  obtain ⟨D, R⟩ := z
  obtain ⟨ho, hb, he, hc, hr⟩ := ha
  change D.flatten = s at he
  subst s
  obtain ⟨hcost, hn⟩ := rows_sound hr
  exact ⟨⟨ho, hh, hb⟩, reconstruct hh ho (hcost.le.trans hc) hn⟩

open PolyRaw (encode_append)

/-- The framed size of a list of lists of naturals is twice the framed size of its
flattening plus one delimiter bit per inner list. -/
public theorem enc_chunks (D : List (List ℕ)) :
    (bitEncode D).length = 2 * (bitEncode D.flatten).length + D.length := by
  induction D with
  | nil => rfl
  | cons v D ih =>
    change (delimit (bitEncode v) ++ bitEncode D).length = _
    rw [List.length_append, length_delimit, List.flatten_cons, encode_append, List.length_append,
      List.length_cons, ih]
    omega

private theorem enc_split {D : Chunks} {t : Split} (he : t.1 ++ t.2.1 ++ t.2.2 = D) :
    (bitEncode t).length ≤ 2 * (bitEncode D).length + 2 := by
  subst D
  change (delimit (bitEncode t.1) ++ (delimit (bitEncode t.2.1) ++ bitEncode t.2.2)).length ≤ _
  simp only [encode_append, List.length_append, length_delimit]
  omega

private theorem enc_repeat (n : ℕ) (t : Split) :
    (bitEncode (List.replicate n t)).length = n * (2 * (bitEncode t).length + 1) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change (delimit (bitEncode t) ++ bitEncode (List.replicate n t)).length = _
    rw [List.length_append, length_delimit, ih, Nat.succ_mul n, Nat.add_comm]

-- Charge repeated splits to the total price, not the maximum price times the number of rows.
private theorem build_rows {h : ℕ} {D : Chunks} (hh : 0 < h) (hn : Normal D)
    (M : Chunks) (hm : M ⊆ D) : ∃ R : Rows, List.Forall₂ (Row h D) M R ∧
      (bitEncode R).length ≤ 2 * (cost h M * (4 * (bitEncode D).length + 5)) + M.length := by
  induction M with
  | nil => exact ⟨[], .nil, Nat.zero_le _⟩
  | cons v M ih =>
    obtain ⟨R, hr, hb⟩ := ih fun a ha => hm (by simp [ha])
    obtain ⟨hne, hv⟩ := hn v (hm (by simp))
    have ht : ∃ t : Split, t.1 ++ t.2.1 ++ t.2.2 = D ∧
        Row h D v (List.replicate (price h v) t) := by
      by_cases hl : v.length = 1
      · exact ⟨([], [], D), rfl, Or.inl ⟨hl, by simp [price, hl]⟩⟩
      obtain ⟨m, ⟨l, u, he⟩, hm', he'⟩ := hv.resolve_left hl
      have := List.length_pos_iff.mpr hne
      exact ⟨(l, m, u), he, Or.inr ⟨by omega, by simp [price, hl], (l, m, u),
        List.mem_replicate.mpr ⟨by simp [price, hl]; omega, rfl⟩, he, hm', he'⟩⟩
    obtain ⟨t, he, ht⟩ := ht
    refine ⟨List.replicate (price h v) t :: R, .cons ht hr, ?_⟩
    change (delimit (bitEncode (List.replicate (price h v) t)) ++ bitEncode R).length ≤ _
    have hcost : cost h (v :: M) = price h v + cost h M := rfl
    rw [List.length_append, length_delimit, enc_repeat, List.length_cons, hcost, Nat.add_mul]
    have hle := Nat.mul_le_mul_left (price h v) (show 2 * (bitEncode t).length + 1 ≤
      4 * (bitEncode D).length + 5 by have := enc_split he; omega)
    omega

private noncomputable def bound : Polynomial ℕ :=
  6 * Polynomial.X + 1 + (2 * (Polynomial.X * (12 * Polynomial.X + 5)) + Polynomial.X)

private theorem complete {h : ℕ} {i : Input}
    (hw : WellFormed (withCost h i))
    (hf : InternalMacroDataCompressionFeasible (withCost h i)) :
    ∃ z : Cert, (bitEncode z).length ≤ bound.eval (bitEncode i).length ∧ Accepts h i z := by
  obtain ⟨k, s, B⟩ := i
  have hh : 0 < h := hw.2.1
  have hmin : InternalMacroDataCompressionFeasible (k, s, h, min B s.length) := by
    rcases le_total B s.length with hB | hB
    · rw [min_eq_left hB]
      exact hf
    rw [min_eq_right hB]
    refine ⟨s.map Sum.inl, ?_, ?_, fun _ => [], fun _ _ => by simp, .refl⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hw.1 b hb
    · simp [pointerCount, List.countP_map, Function.comp_def]
  obtain ⟨D, he, hc, hn⟩ := extract_chunks hh hmin
  obtain ⟨R, hr, hb⟩ := build_rows hh hn D (by rfl)
  refine ⟨(D, R), ?_, hw.1, hw.2.2, he, (rows_sound hr).1.ge.trans (le_min_iff.mp hc).1, hr⟩
  let n := (bitEncode (k, s, B)).length
  have hs : (bitEncode s).length ≤ n :=
    (PolyRaw.length_encode_fst_le (s, B)).trans (PolyRaw.length_encode_snd_le (k, s, B))
  have hl := (PolyRaw.length_le_encode_list s).trans hs
  have hd := chunks_le (D := D) fun v hv => (hn v hv).1
  rw [he] at hd
  have hd' : (bitEncode D).length ≤ 3 * n := by rw [enc_chunks, he]; omega
  have hmul : cost h D * (4 * (bitEncode D).length + 5) ≤ n * (12 * n + 5) :=
    Nat.mul_le_mul ((le_min_iff.mp hc).2.trans hl) (by omega)
  change (delimit (bitEncode D) ++ bitEncode R).length ≤ bound.eval n
  rw [List.length_append, length_delimit]
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

/-! ### Checking the raw frames -/

open Computability Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Bits := List Bool

/-- Concatenating two successfully decoded list encodings gives an encoding of their
concatenation, even if the given element encodings are not canonical. -/
public theorem decoded_append {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {a b : List Bool} {u v : List α} (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    bitDecode (a ++ b) = some (u ++ v) := by
  change (undelimitBlocks a).bind (List.mapM bitDecode) = some u at ha
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp ha
  rw [blocks_decode_sound hp]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hp ha hm
  induction hf with
  | nil => simpa using hb
  | cons hd _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit,
      hd, Option.bind_some, ih, Option.map_some, List.cons_append]

/-- On two successfully decoded lists, `all2` checks `List.Forall₂ Q` if, with the given
context, its predicate tests `Q` on every pair of successfully decoded elements. -/
public theorem all2_iff {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] {P : List Bool → List Bool → List Bool → Bool}
    {c a b : List Bool}
    {u : List α} {v : List β} (ha : bitDecode a = some u) (hb : bitDecode b = some v)
    (Q : α → β → Prop) (hp : ∀ x y i j, bitDecode x = some i → bitDecode y = some j →
      (P c x y = true ↔ Q i j)) : all2 P c a b = true ↔ List.Forall₂ Q u v := by
  classical
  rw [all2_decode (Q := fun i j => decide (Q i j)) ha hb (fun x y i j hx hy =>
    Bool.eq_iff_iff.mpr ((hp x y i j hx hy).trans decide_eq_true_iff.symm)),
    List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  simp only [Prod.forall, decide_eq_true_iff]

/-- Compare two framed lists of naturals by decoded value, rejecting incomplete frames. -/
@[expose] public def eqWord (x y : List Bool) :=
  all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] x y

/-- Compare two framed lists of lists of naturals by decoded value, rejecting incomplete
frames at either level. -/
@[expose] public def eqChunks (x y : List Bool) := all2 (fun _ => eqWord) [] x y

private theorem eqWord_iff {x y : Bits} {a b : List ℕ} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : eqWord x y = true ↔ a = b := by
  unfold eqWord
  rw [all2_iff hx hy Eq (fun _ _ _ _ ha hb => by
    simp only [Option.some.inj ha, Option.some.inj hb, decide_eq_true_iff]), List.forall₂_eq_eq_eq]

/-- On encodings of lists of lists of naturals, `eqChunks` accepts exactly equal values. -/
public theorem eqChunks_iff {x y : List Bool} {a b : List (List ℕ)} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : eqChunks x y = true ↔ a = b := by
  unfold eqChunks
  rw [all2_iff (P := fun _ => eqWord) hx hy Eq (fun _ _ _ _ ha hb => eqWord_iff ha hb),
    List.forall₂_eq_eq_eq]

private theorem nat_roundtrip (n : ℕ) : decodeNat (bitEncode n) = n :=
  Option.some.inj (bitDecode_bitEncode n)

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem polyWord {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun b => eqWord (x b) (y b) := by
  unfold eqWord
  apply polyAll2 _ (polyConst []) hx hy
  exact polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

/-- Comparing the outputs of two polynomial-time bitstring maps with `eqChunks` takes
polynomial time. -/
public theorem polyChunks {x y : List Bool → List Bool} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun b => eqChunks (x b) (y b) := by
  unfold eqChunks
  apply polyAll2 _ (polyConst []) hx hy
  exact polyWord (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

/-! ### Typed chunk verifier -/

-- Use a positive price on every pair. The positivity hypothesis of `mem_NP_of_polyTime_cost`
-- makes `max 1` leave the supplied cost unchanged whenever the triple decodes.
private def check (p : (ℕ × Input) × Cert) : Bool :=
  let i := p.1.2
  let D := p.2.1
  let R := p.2.2
  i.2.1.all (fun a => decide (a < i.1)) && decide (0 < i.2.2) &&
    decide (D.flatten = i.2.1) && decide (R.flatten.length ≤ i.2.2) &&
    decide (D.length = R.length) && (D.zip R).all fun r =>
      (decide (r.1.length = 1) && decide (r.2.length = 1)) ||
      (decide (1 < r.1.length) && decide (r.2.length = max 1 p.1.1) &&
        r.2.any fun t => decide (t.1 ++ t.2.1 ++ t.2.2 = D) &&
          decide (1 < t.2.1.length) && decide (t.2.1.flatten = r.1))

private theorem check_iff (a : ℕ × Input) (z : Cert) :
    check (a, z) = true ↔ Accepts (max 1 a.1) a.2 z := by
  simp only [check, Accepts, Row, Explains, List.forall₂_iff_zip, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Prod.forall, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [Nat.max_def]
  fun_prop

private def Yes (a : ℕ × Input) : Prop :=
  WellFormed (withCost (max 1 a.1) a.2) ∧
    InternalMacroDataCompressionFeasible (withCost (max 1 a.1) a.2)

open Classical in
private noncomputable def packedDec (y : Bits) : Bool :=
  (bitDecode (α := ℕ × Input) y).elim false fun a => decide (Yes a)

private theorem packed_mem_NP : packedDec ∈ Cslib.Complexity.NP := by
  have cWord := polyCanonical_list polyCanonical_nat
  have dWord := polyDecodable_list polyDecodable_nat
  have cChunks := polyCanonical_list cWord
  have dChunks := polyDecodable_list dWord
  have cSplit := polyCanonical_prod cChunks (polyCanonical_prod cChunks cChunks)
  have dSplit := polyDecodable_prod dChunks (polyDecodable_prod dChunks dChunks)
  refine mem_NP_of_polyRaw (P := Yes)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod cWord polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod dWord polyDecodable_nat)))
    (polyCanonical_prod cChunks (polyCanonical_list (polyCanonical_list cSplit)))
    (polyDecodable_prod dChunks (polyDecodable_list (polyDecodable_list dSplit)))
    ?_ polyCheck ?_ bound ?_
  · intro y
    cases hy : bitDecode (α := ℕ × Input) y <;> simp [packedDec, hy]
  · exact fun a z hz => sound (le_max_left 1 a.1) ((check_iff a z).mp hz)
  · rintro a ⟨hw, hf⟩
    obtain ⟨z, hz, ha⟩ := complete hw hf
    exact ⟨z, (check_iff a z).mpr ha,
      hz.trans (TM2Composition.eval_mono bound (PolyRaw.length_encode_snd_le a))⟩

/-- **Membership in NP with a polynomial-time pointer cost.** Let `h` and `f` be polynomial-time
maps on bit strings such that `decodeNat (h x)` is positive whenever `f x` decodes to an
instance. Then the decision problem sending `x` to
`internalMacroDataCompressionFixedPointerCostDec (decodeNat (h x)) (f x)` belongs to NP. -/
public theorem mem_NP_of_polyTime_cost {h f : List Bool → List Bool}
    (hh : IsPolyTime h) (hf : IsPolyTime f)
    (hpos : ∀ x (i : InternalMacroDataCompressionFixedPointerCostInstance),
      bitDecode (f x) = some i → 0 < decodeNat (h x)) :
    (fun x => internalMacroDataCompressionFixedPointerCostDec (decodeNat (h x)) (f x)) ∈
      Cslib.Complexity.NP := by
  classical
  have he : (fun x => internalMacroDataCompressionFixedPointerCostDec (decodeNat (h x)) (f x)) =
      packedDec ∘ (fun x => delimit (h x) ++ f x) := by
    funext x
    simp only [Function.comp_apply, packedDec, bitDecode_prod_of_undelimit (undelimit_delimit _ _),
      bitDecode_nat, Option.bind_some, internalMacroDataCompressionFixedPointerCostDec]
    cases hi : bitDecode (α := Input) (f x) with
    | none => rfl
    | some i => simp [Yes, max_eq_right (show 1 ≤ decodeNat (h x) from hpos x i hi)]
  rw [he]
  exact comp_mem_NP packed_mem_NP (polyPack hh hf)

/-- **INTERNAL MACRO DATA COMPRESSION belongs to NP for every fixed pointer cost `h ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem internalMacroDataCompressionFixedPointerCost_mem_NP (h : ℕ) (hh : 2 ≤ h) :
    internalMacroDataCompressionFixedPointerCostDec h ∈ Cslib.Complexity.NP := by
  simpa only [nat_roundtrip] using mem_NP_of_polyTime_cost (polyConst (bitEncode h)) polyId
    (fun _ _ _ => by rw [nat_roundtrip]; omega)

end MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
