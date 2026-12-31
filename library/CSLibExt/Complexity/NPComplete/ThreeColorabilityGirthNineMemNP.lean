/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.PairProjection
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# 3-colorability of graphs of girth at least nine belongs to NP

Keep the sparse certificate and verifier for fixed three-colorability. In addition, for each
edge `ab`, search for a walk of length at most seven from `b` to `a` avoiding that edge. Such a
walk shortens to a path, which closes with `ab` to give a cycle of length at most eight. Conversely,
removing the first edge of a short cycle gives such a walk, possibly in reverse.

At every step the search scans the edge list rather than enumerating the vertices. The depth is
fixed, so the search on the decoded edge list is raw polynomial-time, and `PolyRaw.decodeElim` runs
it on a bit string, even for a large binary count of isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring (Graph GraphColoringInstance)

/-! ### Walks avoiding one edge -/

-- From `x` to `a` in at most `k` steps, without using the edge between `a` and `b`.
private def detour (E : List (ℕ × ℕ)) (a b : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = a)
  | k + 1, x => decide (x = a) || E.any fun e =>
      decide (s(a, b) ≠ s(e.1, e.2)) &&
        ((decide (x = e.1) && detour E a b k e.2) || (decide (x = e.2) && detour E a b k e.1))

private theorem detour_iff {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i)
    (a b : Fin i.1) (k : ℕ) (x : Fin i.1) :
    detour i.2.1 a b k x = true ↔
      ∃ p : (Graph i).Walk x a, p.length ≤ k ∧ s(a, b) ∉ p.edges := by
  induction k generalizing x with
  | zero =>
    rw [detour, decide_eq_true_eq, ← Fin.ext_iff]
    constructor
    · rintro rfl
      exact ⟨.nil, le_rfl, by simp⟩
    · rintro ⟨p, hp, -⟩
      cases p with
      | nil => rfl
      | cons => simp at hp
  | succ k ih =>
    simp only [detour, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro (heq | ⟨⟨u, v⟩, he, hne, hstep⟩)
      · obtain rfl := Fin.ext heq
        exact ⟨.nil, Nat.zero_le _, by simp⟩
      obtain ⟨hu, hv, huv, -⟩ := hw.2 (u, v) he
      let y : Fin i.1 := ⟨u, hu⟩
      let z : Fin i.1 := ⟨v, hv⟩
      have hadj : (Graph i).Adj y z := ⟨fun h => huv (congrArg Fin.val h), Or.inl he⟩
      have hd : s(a, b) ≠ s(y, z) := by
        simpa only [ne_eq, Sym2.eq_iff, Fin.ext_iff, y, z] using hne
      rcases hstep with ⟨hx, hq⟩ | ⟨hx, hq⟩
      · have : x = y := Fin.ext hx
        subst x
        obtain ⟨p, hp, hd'⟩ := (ih z).mp hq
        exact ⟨.cons hadj p, Nat.succ_le_succ hp, by simp [hd, hd']⟩
      · have : x = z := Fin.ext hx
        subst x
        obtain ⟨p, hp, hd'⟩ := (ih y).mp hq
        have hdRev : s(a, b) ≠ s(z, y) := by rwa [Sym2.eq_swap (a := z)]
        exact ⟨.cons hadj.symm p, Nat.succ_le_succ hp, by simp [hdRev, hd']⟩
    · rintro ⟨p, hp, hd⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ y _ hxy q =>
        rw [Walk.length_cons, Nat.succ_le_succ_iff] at hp
        rw [Walk.edges_cons, List.mem_cons, not_or] at hd
        have hne : s(a.val, b.val) ≠ s(x.val, y.val) := by
          simpa only [ne_eq, Sym2.eq_iff, Fin.ext_iff] using hd.1
        have hq := (ih y).mpr ⟨q, hp, hd.2⟩
        change x ≠ y ∧ ((x.val, y.val) ∈ i.2.1 ∨ (y.val, x.val) ∈ i.2.1) at hxy
        right
        rcases hxy.2 with he | he
        · exact ⟨_, he, hne, Or.inl ⟨rfl, hq⟩⟩
        · rw [Sym2.eq_swap (a := x.val)] at hne
          exact ⟨_, he, hne, Or.inr ⟨rfl, hq⟩⟩

public def shortCycle (E : List (ℕ × ℕ)) : Bool := E.any fun e => detour E e.1 e.2 7 e.2

public theorem shortCycle_iff {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i) :
    shortCycle i.2.1 = false ↔ 9 ≤ (Graph i).egirth := by
  rw [← Bool.not_eq_true, shortCycle, List.any_eq_true, le_egirth]
  constructor
  · intro h a w hc
    cases w with
    | nil => exact absurd .nil hc.not_nil
    | @cons _ b _ hab p =>
      have hd := ((Walk.cons_isCycle_iff p hab).mp hc).2
      rw [Walk.length_cons]
      norm_cast
      by_contra! hlen
      apply h
      change a ≠ b ∧ ((a.val, b.val) ∈ i.2.1 ∨ (b.val, a.val) ∈ i.2.1) at hab
      rcases hab.2 with he | he
      · exact ⟨_, he, (detour_iff hw a b 7 b).mpr ⟨p, by omega, hd⟩⟩
      · rw [Sym2.eq_swap] at hd
        exact ⟨_, he, (detour_iff hw b a 7 a).mpr
          ⟨p.reverse, by rw [Walk.length_reverse]; omega, by simpa using hd⟩⟩
  · rintro hg ⟨⟨u, v⟩, he, h⟩
    obtain ⟨hu, hv, huv, -⟩ := hw.2 (u, v) he
    let a : Fin i.1 := ⟨u, hu⟩
    let b : Fin i.1 := ⟨v, hv⟩
    have hab : (Graph i).Adj a b := ⟨fun e => huv (congrArg Fin.val e), Or.inl he⟩
    obtain ⟨p, hp, hd⟩ := (detour_iff hw a b 7 b).mp h
    have hc := (Walk.cons_isCycle_iff p.bypass hab).mpr
      ⟨p.bypass_isPath, fun hm => hd (p.edges_bypass_subset_edges hm)⟩
    have hlen := hg a _ hc
    rw [Walk.length_cons] at hlen
    norm_cast at hlen
    have := p.length_bypass_le_length
    omega

/-! ### Searching the encoded edge list -/

/-- The list of pairs of natural numbers that `s` decodes to, or the empty list if `s` does not
decode to such a list. -/
public def edgeFrames (s : List Bool) : List (ℕ × ℕ) := (bitDecode s).getD []

public theorem edgeFrames_eq {s : List Bool} {E : List (ℕ × ℕ)} (h : bitDecode s = some E) :
    edgeFrames s = E := by
  rw [edgeFrames, h, Option.getD_some]

-- Each step of the search scans the edge list, so induction on the depth suffices.
private theorem polyDetour (k : ℕ) {α : Type} [BitstringEncoding α] {E : α → List (ℕ × ℕ)}
    {a b x : α → ℕ} (hE : PolyRaw E) (ha : PolyRaw a) (hb : PolyRaw b) (hx : PolyRaw x) :
    PolyRaw fun z => detour (E z) (a z) (b z) k (x z) := by
  induction k generalizing α with
  | zero =>
    simp only [detour]
    fun_prop
  | succ k ih =>
    simp only [detour, ne_eq, Sym2.eq_iff, decide_not, Bool.decide_or, Bool.decide_and]
    fun_prop (disch := assumption)

@[expose] public def girthTest (s : List Bool) : Bool :=
  !shortCycle (edgeFrames (firstFrame (afterFrame s)))

public theorem polyGirthTest : IsPolyTime girthTest := by
  have h : PolyRaw fun E : List (ℕ × ℕ) => !shortCycle E := by
    unfold shortCycle
    exact .not_comp (.any_comp (by fun_prop)
      (polyDetour 7 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
  convert (polyAfterFrame.comp polyFirstFrame).comp (h.decodeElim
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) true) using 1
  funext s
  simp only [girthTest, edgeFrames, Function.comp_apply]
  cases bitDecode (α := List (ℕ × ℕ)) (firstFrame (afterFrame s)) <;> rfl

/-! ### Restricting fixed three-colorability -/

open FixedKColorability (fixedKColorabilityDec fixedKColorabilityDec_mem_NP)

private theorem decision_eq (x : List Bool) :
    threeColorabilityGirthNineDec x = (fixedKColorabilityDec 3 x && girthTest x) := by
  classical
  delta threeColorabilityGirthNineDec fixedKColorabilityDec
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    have hE := (decode_pair_fields (decode_pair_fields hx).2).1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      WellFormed, FixedKColorability.WellFormed, girthTest, edgeFrames_eq hE, Bool.not_eq_true']
    by_cases hw : GraphColoring.WellFormed i
    · rw [shortCycle_iff hw]
      tauto
    · simp [hw]

/-- **3-COLORABILITY OF GRAPHS OF GIRTH AT LEAST 9 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityGirthNine_mem_NP :
    threeColorabilityGirthNineDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := fixedKColorabilityDec_mem_NP 3
  refine ⟨p, fun q => R q && girthTest q.1,
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hR
      (Cslib.Complexity.isPolyTime_fst.comp polyGirthTest), fun x => ?_⟩
  simp only [decision_eq, Bool.and_eq_true, hiff, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine
