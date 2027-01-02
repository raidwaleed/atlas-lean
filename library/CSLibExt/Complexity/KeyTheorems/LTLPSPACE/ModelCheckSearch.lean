/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.LTLPSPACEDefs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SuccinctFairPath
import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.PositionTableau
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# LTL model checking by a search for a fair path

A decision problem which asks one query to LTL model checking is in `PSPACE`
(`mem_PSPACE_of_modelCheck`). The paths of a Kripke structure which violate an LTL formula are
presented as fair infinite paths of bitstrings
(`Cslib.Complexity.SuccinctReachability.HasFairPath`), with one bit for each edge of the structure
and one for each token of the formula.

## References

* M. Y. Vardi, "An automata-theoretic approach to linear temporal logic", in *Logics for
  Concurrency: Structure versus Automata*, LNCS 1043, Springer, 1996, pp. 238-266, Theorem 25.
* A. P. Sistla and E. M. Clarke, "The complexity of propositional linear temporal logics",
  *J. ACM* 32 (1985), 733-749.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete

open Cslib.LTL Cslib.LTL.Word Cslib.Complexity.SuccinctReachability Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

set_option autoImplicit false

-- Number of worlds, edges, true atoms of each world, start world and token list.
private abbrev Inst := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ

/-! ### Selected edges -/

-- The first edge whose bit is set.
private def cur (E : List (ℕ × ℕ)) (c : List Bool) : ℕ × ℕ :=
  (((E.zip c).filter fun y => y.2).headD (E.headD (0, 0), false)).1

private theorem cur_mem {E : List (ℕ × ℕ)} (hE : E ≠ []) (c : List Bool) : cur E c ∈ E := by
  unfold cur
  generalize h : ((E.zip c).filter fun y => y.2) = f
  cases f with
  | nil =>
    cases E with
    | nil => exact absurd rfl hE
    | cons e E => simp
  | cons y f =>
    have hy : y ∈ (E.zip c).filter fun y => y.2 := by rw [h]; exact List.mem_cons_self
    exact (List.of_mem_zip (List.mem_of_mem_filter hy)).1

private theorem cur_select {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) (v : List Bool) :
    cur E ((E.map fun e' => decide (e' = e)) ++ v) = e := by
  have h : (E.zip ((E.map fun e' => decide (e' = e)) ++ v)).filter (fun y => y.2) =
      (E.filter fun e' => decide (e' = e)).map fun e' => (e', true) := by
    clear he
    induction E with
    | nil => simp
    | cons a E ih => by_cases h : a = e <;> simp [h, ih]
  have hm : e ∈ E.filter fun e' => decide (e' = e) := List.mem_filter.mpr ⟨he, by simp⟩
  unfold cur
  rw [h]
  generalize hf : (E.filter fun e' => decide (e' = e)) = f at hm
  cases f with
  | nil => simp at hm
  | cons a f =>
    have ha : a ∈ E.filter fun e' => decide (e' = e) := by rw [hf]; exact List.mem_cons_self
    simpa using (List.mem_filter.mp ha).2

/-! ### Configurations: a selected edge and a truth annotation -/

-- A configuration has one bit for each edge and one for each token.
private def bit (a : Inst) (c : List Bool) (i : ℕ) : Bool := (c.drop a.2.1.length).getD i false

-- The tokens of the atoms which are true at the source of the selected edge.
private def squares (a : Inst) (c : List Bool) : List ℕ :=
  (a.2.2.1.getD (cur a.2.1 c).1 []).map fun n => n * n

private def initial (q : Inst × List Bool) : Bool :=
  decide ((cur q.1.2.1 q.2).1 = q.1.2.2.2.1) && !bit q.1 q.2 0

private def next (q : Inst × (List Bool × List Bool)) : Bool :=
  decide ((cur q.1.2.1 q.2.1).2 = (cur q.1.2.1 q.2.2).1) &&
    q.1.2.2.2.2.zipIdx.all fun y => decide (bit q.1 q.2.1 y.2 =
      required q.1.2.2.2.2 (fun t => decide (t ∈ squares q.1 q.2.1)) (bit q.1 q.2.1) (bit q.1 q.2.2)
        y.1 y.2)

private def fair (q : Inst × List Bool) : List Bool :=
  (q.1.2.1.map fun _ => true) ++ q.1.2.2.2.2.zipIdx.map fun y =>
    if y.1 = 30 then !bit q.1 q.2 y.2 || bit q.1 q.2 (second q.1.2.2.2.2 y.2) else true

private def size (a : Inst) : List Bool :=
  (a.2.1.map fun _ => false) ++ a.2.2.2.2.map fun _ => false

private theorem length_size (a : Inst) : (size a).length = a.2.1.length + a.2.2.2.2.length := by
  simp [size]

private theorem getD_fair_left {a : Inst} {c : List Bool} {j : ℕ} (hj : j < a.2.1.length) :
    (fair (a, c)).getD j false = true := by
  rw [fair, List.getD_append _ _ _ _ (by simpa using hj),
    List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

private theorem getD_fair_right {a : Inst} {c : List Bool} {i t : ℕ}
    (h : a.2.2.2.2[i]? = some t) : (fair (a, c)).getD (a.2.1.length + i) false =
      if t = 30 then !bit a c i || bit a c (second a.2.2.2.2 i) else true := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [fair, List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]
  simp

private theorem hasFairPath_iff {a : Inst} {φ : Formula ℕ} (hl : a.2.2.2.2 = φ.tokens)
    (hE : a.2.1 ≠ []) : HasFairPath initial next fair a (size a).length ↔
      ∃ w : Cslib.ωSequence ℕ, ModelChecking.IsRun (kripkeLTS a.2.1) {a.2.2.2.1} w ∧
        ¬ Satisfies (fun w n => n ∈ a.2.2.1.getD w []) w φ := by
  have hA (w : ℕ → ℕ × ℕ) (n m : ℕ) : decide (m * m ∈ (a.2.2.1.getD (w n).1 []).map
      fun n => n * n) = true ↔ m ∈ a.2.2.1.getD (w n).1 [] := by
    simp [List.mem_map, Nat.mul_self_inj]
  constructor
  · rintro ⟨ss, -, hI, hT, hO⟩
    let w : Cslib.ωSequence ℕ := ⟨fun n => (cur a.2.1 (ss n)).1⟩
    simp only [initial, next, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at hI hT
    refine ⟨w, (ModelChecking.isRun_iff _ _ _).mpr ⟨hI.1, fun n => ⟨(), ?_⟩⟩, fun h => ?_⟩
    · have := cur_mem hE (ss n)
      change ((cur a.2.1 (ss n)).1, (cur a.2.1 (ss (n + 1))).1) ∈ a.2.1
      rwa [← (hT n).1]
    · have key := annotation_iff (l := φ.tokens) (w := w)
        (v := fun w n => n ∈ a.2.2.1.getD w []) (A := fun n t => decide (t ∈ squares a (ss n)))
        (V := fun n => bit a (ss n)) (fun n m => hA (fun n => cur a.2.1 (ss n)) n m)
        (fun n i t hi => ?_) (fun i hi N => ?_) φ 0 [] (by simp) 0
      · rw [satisfiesAt_zero] at key
        exact absurd (key.mpr h) (by rw [hI.2]; simp)
      · have := (hT n).2 (t, i) (List.mem_zipIdx_iff_getElem?.mpr (by rw [hl]; exact hi))
        rwa [hl] at this
      · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
        rw [← hl] at hi hlt
        obtain ⟨n, hn, h⟩ := hO (a.2.1.length + i) (by rw [length_size]; omega) N
        rw [getD_fair_right hi, ite_eq_left rfl, Bool.or_eq_true, Bool.not_eq_true', hl] at h
        exact ⟨n, hn, h⟩
  · rintro ⟨w, hw, hn⟩
    obtain ⟨h0, hw⟩ := (ModelChecking.isRun_iff _ _ _).mp hw
    have he (n : ℕ) : (w n, w (n + 1)) ∈ a.2.1 := (hw n).choose_spec
    let val : ℕ → ℕ → Prop := fun w n => n ∈ a.2.2.1.getD w []
    let ss (n : ℕ) : List Bool := (a.2.1.map fun e => decide (e = (w n, w (n + 1)))) ++
      (List.range φ.tokens.length).map (truthAt val w φ.tokens n)
    have hc (n : ℕ) : cur a.2.1 (ss n) = (w n, w (n + 1)) := cur_select (he n) _
    have hb (n : ℕ) : bit a (ss n) = truthAt val w φ.tokens n := by
      funext i
      rw [bit, List.drop_left' (by simp)]
      rcases Nat.lt_or_ge i φ.tokens.length with hi | hi
      · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
        simp
      · rw [List.getD_eq_default _ _ (by simpa using hi), truthAt_of_length_le hi]
    refine ⟨ss, fun n => ?_, ?_, fun n => ?_, fun j hj N => ?_⟩
    · simp [ss, length_size, hl]
    · simp only [initial, hc, hb, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      exact ⟨h0, Bool.eq_false_iff.mpr fun h => hn ((truthAt_zero φ).mp h)⟩
    · simp only [next, hc, hb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, true_and]
      intro y hy
      rw [hl] at hy ⊢
      refine truthAt_eq_required (A := fun n t => decide (t ∈ squares a (ss n))) (fun n m => ?_)
        n y.2 y.1 (List.mem_zipIdx_iff_getElem?.mp hy)
      have := hA (fun n => (w n, w (n + 1))) n m
      simpa only [squares, hc] using this
    · rw [length_size] at hj
      rcases Nat.lt_or_ge j a.2.1.length with h | h
      · exact ⟨N, le_rfl, getD_fair_left h⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        have hi : i < a.2.2.2.2.length := by omega
        have hi' := List.getElem?_eq_getElem hi
        by_cases ht : a.2.2.2.2[i] = 30
        · rw [ht] at hi'
          obtain ⟨n, hn, h⟩ := truthAt_fair (v := val) (w := w) (hl ▸ hi') N
          refine ⟨n, hn, ?_⟩
          rw [getD_fair_right hi', ite_eq_left rfl, hb, hl, Bool.or_eq_true, Bool.not_eq_true']
          exact h
        · exact ⟨N, le_rfl, by rw [getD_fair_right hi', ite_eq_right ht]⟩

/-! ### Polynomial time -/

section Poly

variable {α : Type} [BitstringEncoding α] {f : α → Inst} {g g' : α → List Bool}

private theorem polyCur (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => cur (f a).2.1 (g a) := by
  have hE : PolyRaw fun a => (f a).2.1 := (hf.comp .snd).comp .fst
  have h : PolyRaw fun a => ((f a).2.1.zip (g a)).filter fun y => y.2 :=
    PolyRaw.filter_comp (p := fun _ y => y.2) ((hE.pair hg).comp .zip) (PolyRaw.snd.comp .snd)
  refine (((PolyRaw.listMap (f := fun _ y => y.1) h (PolyRaw.snd.comp .fst)).append
    hE).headD_comp (0, 0)).congr fun a => ?_
  unfold cur
  cases ((f a).2.1.zip (g a)).filter fun y => y.2 <;> rfl

private theorem polyBit (hf : PolyRaw f) (hg : PolyRaw g) {i : α → ℕ} (hi : PolyRaw i) :
    PolyRaw fun a => bit (f a) (g a) (i a) :=
  (hg.drop_comp (((hf.comp .snd).comp .fst).comp .length)).getD_comp hi false

private theorem polySquares (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => squares (f a) (g a) := by
  have hv : PolyRaw fun a => (f a).2.2.1 := ((hf.comp .snd).comp .snd).comp .fst
  exact PolyRaw.listMap (f := fun _ n => n * n) (hv.getD_comp ((polyCur hf hg).comp .fst) [])
    (PolyRaw.snd.natMul .snd)

private theorem polyTokens (hf : PolyRaw f) : PolyRaw fun a => (f a).2.2.2.2 :=
  ((hf.comp .snd).comp .snd).comp (PolyRaw.snd.comp .snd)

private theorem polySecond {l : α → List ℕ} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun a => second (l a) (i a) :=
  (hi.comp .succ).natAdd ((hl.drop_comp (hi.comp .succ)).comp polyFirstLength)

private theorem polyRequired (hf : PolyRaw f) (hg : PolyRaw g) (hg' : PolyRaw g') {t i : α → ℕ}
    (ht : PolyRaw t) (hi : PolyRaw i) : PolyRaw fun a => required (f a).2.2.2.2
      (fun t => decide (t ∈ squares (f a) (g a))) (bit (f a) (g a)) (bit (f a) (g' a))
        (t a) (i a) := by
  have hs := polySecond (polyTokens hf) hi
  have ht' (n : ℕ) : PolyRaw fun a => decide (t a = n) := ht.decide_eq (.const n)
  exact ((ht' 2).ite (.const true) ((ht' 6).ite (polyBit hf hg (hi.comp .succ)).not_comp
    ((ht' 12).ite ((polyBit hf hg (hi.comp .succ)).and_comp (polyBit hf hg hs))
      ((ht' 20).ite (polyBit hf hg' (hi.comp .succ)) ((ht' 30).ite ((polyBit hf hg hs).or_comp
        ((polyBit hf hg (hi.comp .succ)).and_comp (polyBit hf hg' hi)))
          (ht.decide_mem (polySquares hf hg))))))).congr fun a => by simp [required]

end Poly

private theorem polyInitial : PolyRaw initial :=
  (((polyCur .fst .snd).comp .fst).decide_eq (((PolyRaw.fst.comp .snd).comp .snd).comp
    (PolyRaw.snd.comp .fst))).and_comp (polyBit .fst .snd (.const 0)).not_comp

private theorem polyNext : PolyRaw next := by
  have hq : PolyRaw fun r : (Inst × (List Bool × List Bool)) × (ℕ × ℕ) => r.1.1 :=
    PolyRaw.fst.comp .fst
  have hc : PolyRaw fun r : (Inst × (List Bool × List Bool)) × (ℕ × ℕ) => r.1.2.1 :=
    (PolyRaw.fst.comp .snd).comp .fst
  have hc' : PolyRaw fun r : (Inst × (List Bool × List Bool)) × (ℕ × ℕ) => r.1.2.2 :=
    (PolyRaw.fst.comp .snd).comp .snd
  have ht : PolyRaw fun r : (Inst × (List Bool × List Bool)) × (ℕ × ℕ) => r.2.1 :=
    PolyRaw.snd.comp .fst
  have hi : PolyRaw fun r : (Inst × (List Bool × List Bool)) × (ℕ × ℕ) => r.2.2 :=
    PolyRaw.snd.comp .snd
  exact (((polyCur .fst (PolyRaw.snd.comp .fst)).comp .snd).decide_eq
    ((polyCur .fst (PolyRaw.snd.comp .snd)).comp .fst)).and_comp
      (PolyRaw.all_comp ((polyTokens .fst).comp .zipIdx)
        ((polyBit hq hc hi).decide_eq (polyRequired hq hc hc' ht hi)))

private theorem polyFair : PolyRaw fair := by
  have hq : PolyRaw fun r : (Inst × List Bool) × (ℕ × ℕ) => r.1.1 := PolyRaw.fst.comp .fst
  have hc : PolyRaw fun r : (Inst × List Bool) × (ℕ × ℕ) => r.1.2 := PolyRaw.fst.comp .snd
  have ht : PolyRaw fun r : (Inst × List Bool) × (ℕ × ℕ) => r.2.1 := PolyRaw.snd.comp .fst
  have hi : PolyRaw fun r : (Inst × List Bool) × (ℕ × ℕ) => r.2.2 := PolyRaw.snd.comp .snd
  refine (PolyRaw.listMap (f := fun _ _ => true) ((PolyRaw.fst.comp .snd).comp .fst)
    (.const true)).append (PolyRaw.listMap (h := fun q : Inst × List Bool => q.1.2.2.2.2.zipIdx)
      (f := fun q y => if y.1 = 30 then !bit q.1 q.2 y.2 || bit q.1 q.2 (second q.1.2.2.2.2 y.2)
        else true) ((polyTokens .fst).comp .zipIdx) ?_)
  exact ((ht.decide_eq (.const 30)).ite ((polyBit hq hc hi).not_comp.or_comp
    (polyBit hq hc (polySecond (polyTokens hq) hi))) (.const true)).congr fun r => by simp

private theorem polySize : PolyRaw size :=
  (PolyRaw.listMap (f := fun _ _ => false) (PolyRaw.snd.comp .fst) (.const _)).append
    (PolyRaw.listMap (f := fun _ _ => false) (polyTokens .id) (.const _))

/-! ### Well-formed instances -/

-- Whether an instance satisfies all conditions of model checking but the one on paths. For the
-- successors it suffices to test one world more than there are edges.
private def check (a : Inst) : Bool :=
  isFormula a.2.2.2.2 && (decide (a.2.2.2.1 < a.1) &&
    (a.2.1.all (fun e => decide (e.1 < a.1) && decide (e.2 < a.1)) &&
      ((0, 0) :: a.2.1).zipIdx.all fun y => decide (a.1 ≤ y.2) ||
        a.2.1.any fun e => decide (e.1 = y.2)))

private theorem polyCheck : PolyRaw check := by
  have hE : PolyRaw fun a : Inst => a.2.1 := PolyRaw.snd.comp .fst
  have hn : PolyRaw fun a : Inst => a.1 := .fst
  have hs : PolyRaw fun a : Inst => a.2.2.2.1 := ((PolyRaw.snd.comp .snd).comp .snd).comp .fst
  refine ((polyTokens .id).comp polyIsFormula).and_comp ((hs.decide_lt hn).and_comp
    ((PolyRaw.all_comp hE ?_).and_comp
      (PolyRaw.all_comp (((PolyRaw.const (0, 0)).cons hE).comp .zipIdx) ?_)))
  · exact ((PolyRaw.snd.comp .fst).decide_lt (PolyRaw.fst.comp hn)).and_comp
      ((PolyRaw.snd.comp .snd).decide_lt (PolyRaw.fst.comp hn))
  · have h : PolyRaw fun p : Inst × ((ℕ × ℕ) × ℕ) => p.2.2 := PolyRaw.snd.comp .snd
    refine ((h.decide_lt (PolyRaw.fst.comp hn)).not_comp.congr fun p => by
      rw [← decide_not, decide_eq_decide, Nat.not_lt]).or_comp
      (PolyRaw.any_comp (PolyRaw.fst.comp hE) ?_)
    exact (PolyRaw.snd.comp .fst).decide_eq (PolyRaw.fst.comp h)

private theorem total_iff {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (((0, 0) :: E).zipIdx.all fun y => decide (n ≤ y.2) || E.any fun e => decide (e.1 = y.2)) =
      true ↔ ∀ w, w < n → ∃ v, v < n ∧ (w, v) ∈ E := by
  have h : (((0, 0) :: E).zipIdx.all fun y => decide (n ≤ y.2) ||
      E.any fun e => decide (e.1 = y.2)) = true ↔
        ∀ w ≤ E.length, w < n → ∃ v, v < n ∧ (w, v) ∈ E := by
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · intro h w hw hn
      have hw' : w < ((0, 0) :: E).length := by simp; omega
      rcases h (((0, 0) :: E)[w], w) (List.mem_zipIdx_iff_getElem?.mpr
        (List.getElem?_eq_getElem hw')) with h | ⟨e, he, rfl⟩
      · exact absurd hn (Nat.not_lt.mpr h)
      · exact ⟨e.2, (hE e he).2, he⟩
    · intro h y hy
      have hy' := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hy)).1
      rw [List.length_cons] at hy'
      rcases Nat.lt_or_ge y.2 n with hn | hn
      · obtain ⟨v, -, hv⟩ := h y.2 (by omega) hn
        exact .inr ⟨_, hv, rfl⟩
      · exact .inl hn
  rw [h]
  refine ⟨fun h w hw => ?_, fun h w _ => h w⟩
  rcases Nat.lt_or_ge E.length w with hlt | hle
  · have hsub : Finset.range (E.length + 1) ⊆ (E.map Prod.fst).toFinset := fun i hi => by
      have hi' := Finset.mem_range.mp hi
      obtain ⟨v, -, hv⟩ := h i (by omega) (by omega)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hv, rfl⟩)
    have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [Finset.card_range, List.length_map] at this
    omega
  · exact h w hle hw

/-! ### Model checking in polynomial space -/

private def parse (x : List Bool) : Inst := (bitDecode x).getD (0, ([], ([], (0, []))))

private theorem polyParse : PolyRaw parse := by
  have hn := polyCanonical_nat
  have hd := FrameLoop.polyDecodable_nat
  refine (PolyRaw.of_bits (PolyRaw.decodeElim (α := Inst) (polyCanonical_prod hn (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod hn hn)) (polyCanonical_prod (polyCanonical_list
      (polyCanonical_list hn)) (polyCanonical_prod hn (polyCanonical_list hn)))))
    (FrameLoop.polyDecodable_prod hd (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod hd hd)) (FrameLoop.polyDecodable_prod
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list hd))
          (FrameLoop.polyDecodable_prod hd (FrameLoop.polyDecodable_list hd))))) .id
            (0, ([], ([], (0, [])))))).congr fun x => ?_
  unfold parse
  cases bitDecode (α := Inst) x <;> rfl

private theorem ltlModelCheckDec_eq {x : List Bool} {b : Bool}
    (hb : b = true ↔ HasFairPath initial next fair (parse x) (size (parse x)).length) :
    ltlModelCheckDec x = (check (parse x) && !b) := by
  classical
  rw [ltlModelCheckDec]
  unfold parse at hb ⊢
  cases hx : bitDecode (α := Inst) x with
  | none => simp [check]
  | some a =>
    obtain ⟨n, E, vals, start, l⟩ := a
    simp only [hx, Option.getD_some] at hb ⊢
    by_cases hl : isFormula l = true
    · obtain ⟨φ, rfl⟩ := (isFormula_iff l).mp hl
      simp only [Formula.decodeList_tokens, check, hl, Bool.true_and]
      rw [Bool.eq_iff_iff, ite_eq_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := E), Bool.not_eq_true',
        and_true, Bool.false_eq_true, and_false, or_false]
      constructor
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        obtain ⟨v, -, hv⟩ := h₃ start h₁
        refine ⟨⟨h₁, h₂, (total_iff h₂).mpr h₃⟩, Bool.eq_false_iff.mpr fun h => ?_⟩
        obtain ⟨w, hw, hn⟩ := (hasFairPath_iff rfl (List.ne_nil_of_mem hv)).mp (hb.mp h)
        exact hn (h₄ w hw)
      · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
        rw [total_iff h₂] at h₃
        obtain ⟨v, -, hv⟩ := h₃ start h₁
        refine ⟨h₁, h₂, h₃, fun w hw => by_contra fun hn => ?_⟩
        rw [hb.mpr ((hasFairPath_iff rfl (List.ne_nil_of_mem hv)).mpr ⟨w, hw, hn⟩)] at h₄
        cases h₄
    · simp [decodeList_eq_none hl, check, hl]

/-- **One query to LTL model checking stays in polynomial space.** Let $f$ be a raw polynomial-time
map from bitstrings to bitstrings and let $g$ be a raw polynomial-time test on pairs of a bitstring
and a Boolean. If $L$ is a decision problem with $L(x) = g(x, M(f(x)))$ for every bitstring $x$,
where $M$ is LTL model checking as a decision problem, then $L$ is in $\mathrm{PSPACE}$.

Source: A. P. Sistla and E. M. Clarke, "The complexity of propositional linear temporal logics",
*J. ACM* 32 (1985), 733-749; M. Y. Vardi, "An automata-theoretic approach to linear temporal
logic", in *Logics for Concurrency: Structure versus Automata*, LNCS 1043, Springer, 1996,
pp. 238-266, Theorem 25 (space bound for model checking). -/
public theorem mem_PSPACE_of_modelCheck {L : DecisionProblem} {f : List Bool → List Bool}
    {g : List Bool × Bool → Bool} (hf : PolyRaw f) (hg : PolyRaw g)
    (h : ∀ x, L x = g (x, ltlModelCheckDec (f x))) : L ∈ PSPACE :=
  mem_PSPACE_of_hasFairPath (κ := Inst × List Bool) (c := fun x => (parse (f x), x))
    (post := fun p => g (p.1.2, check p.1.1 && !p.2)) ((hf.comp polyParse).pair .id)
    (I := fun q => initial (q.1.1, q.2)) (T := fun q => next (q.1.1, q.2))
    (O := fun q => fair (q.1.1, q.2)) (z := fun a => size a.1)
    (((PolyRaw.fst.comp .fst).pair .snd).comp polyInitial)
    (((PolyRaw.fst.comp .fst).pair .snd).comp polyNext)
    (((PolyRaw.fst.comp .fst).pair .snd).comp polyFair) (PolyRaw.fst.comp polySize)
    (((PolyRaw.fst.comp .snd).pair (((PolyRaw.fst.comp .fst).comp polyCheck).and_comp
      PolyRaw.snd.not_comp)).comp hg) (fun a c _ => by simp [fair, size])
    fun x b hb => (h x).trans (by rw [ltlModelCheckDec_eq hb])

end MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
