/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrimeAttributeNameDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat

/-!
# SAT reduces to PRIME ATTRIBUTE NAME

`MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName.satDec_polyManyOneRed_primeAttributeName`
reduces SAT through 3-colorability. The distinguished attribute enables the selected vertex
colors to generate vertex markers. Together with the distinguished attribute, all markers
determine every color attribute and an auxiliary attribute. Conflicting color selections,
a marker, or the auxiliary attribute already determine the distinguished attribute.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName

open Cslib.Databases Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

private abbrev Edge := ℕ × ℕ
private abbrev Rule := List ℕ × List ℕ

private def slot (v k : ℕ) : ℕ := 4 * v + k + 2

private theorem slot_inj {v w i j : ℕ} (hi : i < 4) (hj : j < 4)
    (h : slot v i = slot w j) : v = w ∧ i = j := by
  unfold slot at h
  omega

private def colors : List (Fin 3) := [0, 1, 2]

private theorem mem_colors (k : Fin 3) : k ∈ colors := by
  fin_cases k <;> decide

private def endpoints (es : List Edge) : List ℕ :=
  es.flatMap fun e => [e.1, e.2]

private def marks (vs : List ℕ) : List ℕ := vs.map fun v => slot v 3

private def palette (v : ℕ) : List ℕ := colors.map fun (k : Fin 3) => slot v k

private def vertexRules (v : ℕ) : List Rule :=
  ([slot v 3], [0]) :: colors.map fun (k : Fin 3) => ([0, slot v k], [slot v 3])

private def edgeRules (e : Edge) : List Rule :=
  (vertexRules e.1 ++ vertexRules e.2) ++ colors.map
    (fun (k : Fin 3) => ([slot e.1 k, slot e.2 k], [0]))

private def rules (es : List Edge) : List Rule :=
  [([1], [0]), (0 :: marks (endpoints es), 1 :: (endpoints es).flatMap palette)] ++
    es.flatMap edgeRules

private def instanceOf (n : ℕ) (es : List Edge) : PrimeAttributeNameInstance :=
  (4 * n + 2, rules es, 0)

private theorem endpoint_lt {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {v : ℕ} (hv : v ∈ endpoints es) : v < n := by
  rcases List.mem_flatMap.mp hv with ⟨e, he, h⟩
  rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h :
      v = e.1 ∨ v = e.2) with rfl | rfl
  · exact (hb e he).1
  · exact (hb e he).2

private theorem end_left {es : List Edge} {e : Edge} (he : e ∈ es) : e.1 ∈ endpoints es :=
  List.mem_flatMap.mpr ⟨e, he, by simp⟩

private theorem end_right {es : List Edge} {e : Edge} (he : e ∈ es) : e.2 ∈ endpoints es :=
  List.mem_flatMap.mpr ⟨e, he, by simp⟩

private theorem slot_lt {v n k : ℕ} (hv : v < n) (hk : k < 4) :
    slot v k < 4 * n + 2 := by
  unfold slot
  omega

private theorem vertex_rule {es : List Edge} {v : ℕ} {p : Rule}
    (hv : v ∈ endpoints es) (hp : p ∈ vertexRules v) : p ∈ rules es := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hv
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · simp [edgeRules, hp]
  · simp [edgeRules, hp]

private theorem marker_rule {es : List Edge} {v : ℕ} (hv : v ∈ endpoints es) :
    ([slot v 3], [0]) ∈ rules es :=
  vertex_rule hv (by simp [vertexRules])

private theorem hit_rule {es : List Edge} {v : ℕ} (hv : v ∈ endpoints es) (k : Fin 3) :
    ([0, slot v k], [slot v 3]) ∈ rules es :=
  vertex_rule hv (List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_colors k)))

private theorem conflict_rule {es : List Edge} {e : Edge} (he : e ∈ es) (k : Fin 3) :
    ([slot e.1 k, slot e.2 k], [0]) ∈ rules es :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he,
    List.mem_append_right _ (List.mem_map_of_mem (mem_colors k))⟩)

private theorem wellFormed_instance {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (instanceOf n es) := by
  have hslot {v k : ℕ} (hv : v ∈ endpoints es) (hk : k < 4) :=
    slot_lt (endpoint_lt hb hv) hk
  have hvRule {v : ℕ} (hv : v ∈ endpoints es) {p : Rule} (hp : p ∈ vertexRules v) :
      (∀ a ∈ p.1, a < 4 * n + 2) ∧ ∀ a ∈ p.2, a < 4 * n + 2 := by
    simp only [vertexRules, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨k, _, rfl⟩
    · simp [hslot hv (k := 3) (by decide)]
    · simp [hslot hv (k := 3) (by decide), hslot hv (by omega : (k : ℕ) < 4)]
  refine ⟨fun p hp => ?_, by simp [instanceOf]⟩
  change p ∈ rules es at hp
  simp only [rules, List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with rfl | rfl | ⟨e, he, hp⟩
  · simp [instanceOf]
  · simp only [instanceOf, marks, List.mem_map, List.mem_cons, List.mem_flatMap, palette]
    constructor
    · rintro a (rfl | ⟨v, hv, rfl⟩)
      · omega
      · exact hslot hv (by decide)
    · rintro a (rfl | ⟨v, hv, k, _, rfl⟩)
      · omega
      · exact hslot hv (by omega)
  · simp only [edgeRules, List.mem_append, List.mem_map] at hp
    rcases hp with (hp | hp) | ⟨k, _, rfl⟩
    · exact hvRule (end_left he) hp
    · exact hvRule (end_right he) hp
    · have hk : (k : ℕ) < 4 := by omega
      simp [instanceOf, hslot (end_left he) hk, hslot (end_right he) hk]

private def Has {m : ℕ} (S : Finset (Fin m)) (a : ℕ) : Prop :=
  ∃ i ∈ S, i.val = a

private theorem has_val {m : ℕ} {S : Finset (Fin m)} {i : Fin m} :
    Has S i.val ↔ i ∈ S := by
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [Fin.ext h] at hj
  · exact fun hi => ⟨i, hi, rfl⟩

private theorem mem_attrs {m : ℕ} {i : Fin m} {xs : List ℕ} :
    i ∈ attrs m xs ↔ i.val ∈ xs := by
  simp [attrs]

private theorem close_rule {m : ℕ} {rs : List Rule} {S : Finset (Fin m)}
    {p : Rule} (hp : p ∈ rs)
    (h : ∀ a ∈ p.1, Has (attrClosure (deps m rs) S) a)
    {b : ℕ} (hb : b ∈ p.2) (hlt : b < m) :
    Has (attrClosure (deps m rs) S) b := by
  let i : Fin m := ⟨b, hlt⟩
  refine ⟨i, ?_, rfl⟩
  apply rhs_subset_attrClosure (g := ⟨attrs m p.1, attrs m p.2⟩)
  · simp only [deps, List.mem_toFinset, List.mem_map]
    exact ⟨p, hp, rfl⟩
  · exact fun j hj => has_val.mp (h j.val (mem_attrs.mp hj))
  · exact mem_attrs.mpr hb

private theorem superkey_preserves {m : ℕ} {rs : List Rule} {S : Finset (Fin m)}
    (hS : IsSuperkey (deps m rs) S) (P : ℕ → Prop)
    (hfit : ∀ p ∈ rs, ∀ a ∈ p.1, a < m)
    (hclosed : ∀ p ∈ rs, (∀ a ∈ p.1, P a) → ∀ a ∈ p.2, P a)
    (hstart : ∀ i ∈ S, P i.val) (i : Fin m) : P i.val := by
  classical
  let z : Fin m → Bool := fun _ => false
  let t : Fin m → Bool := fun j => !decide (P j.val)
  have agree (j : Fin m) : z j = t j ↔ P j.val := by simp [z, t]
  have hrel : Satisfies ({z, t} : Set (Fin m → Bool)) (deps m rs) := by
    intro f hf a ha b hb h
    simp only [deps, List.mem_toFinset, List.mem_map] at hf
    obtain ⟨p, hp, rfl⟩ := hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have cross (h : ∀ j ∈ attrs m p.1, z j = t j) :
        ∀ j ∈ attrs m p.2, z j = t j := by
      intro j hj
      apply (agree j).mpr
      refine hclosed p hp (fun k hk => ?_) _ (mem_attrs.mp hj)
      exact (agree ⟨k, hfit p hp k hk⟩).mp (h _ (mem_attrs.mpr hk))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · intros; rfl
    · exact cross h
    · exact fun j hj => (cross (fun k hk => (h k hk).symm) j hj).symm
    · intros; rfl
  have heq := hS.eq_of_agree hrel (by simp) (by simp)
    (fun j hj => (agree j).mpr (hstart j hj))
  exact (agree i).mp (congrFun heq i)

private theorem not_superkey_of_missing {m : ℕ} {rs : List Rule} {S : Finset (Fin m)}
    (hfit : ∀ p ∈ rs, ∀ a ∈ p.1, a < m)
    (P : ℕ → Prop) (hclosed : ∀ p ∈ rs, (∀ a ∈ p.1, P a) → ∀ a ∈ p.2, P a)
    (hstart : ∀ i ∈ S, P i.val) (i : Fin m) (hi : ¬ P i.val) :
    ¬ IsSuperkey (deps m rs) S :=
  fun hS => hi (superkey_preserves hS P hfit hclosed hstart i)

private theorem feasible_of_proper {n : ℕ} {es : List Edge} {c : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hc : ColProper c es) :
    PrimeAttributeNameFeasible (instanceOf n es) := by
  classical
  let vs := endpoints es
  let m := 4 * n + 2
  let F := deps m (rules es)
  let x : Fin m := ⟨0, by dsimp [m]; omega⟩
  let released := 1 :: vs.flatMap palette
  let P (a : ℕ) : Prop :=
    (a ≠ 0 ∧ a ∉ marks vs ∧ a ∉ released) ∨ ∃ v ∈ vs, a = slot v (c v)
  let S : Finset (Fin m) := Finset.univ.filter fun i => P i.val
  have hs (i : Fin m) : i ∈ S ↔ P i.val := by simp [S]
  have pzero : ¬ P 0 := by
    rintro (h | ⟨v, _, hv⟩)
    · exact h.1 rfl
    · unfold slot at hv
      omega
  have pone : ¬ P 1 := by
    rintro (h | ⟨v, _, hv⟩)
    · exact h.2.2 (by simp [released])
    · unfold slot at hv
      omega
  have pmark {v : ℕ} (hv : v ∈ vs) : ¬ P (slot v 3) := by
    rintro (h | ⟨w, _, hw⟩)
    · exact h.2.1 (List.mem_map_of_mem hv)
    · have := (slot_inj (by decide) (by omega) hw).2
      omega
  have pcolor {v : ℕ} (hv : v ∈ vs) {k : Fin 3} (hp : P (slot v k)) : k = c v := by
    rcases hp with h | ⟨w, _, hw⟩
    · exact False.elim (h.2.2 (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem (mem_colors k)⟩)))
    · obtain ⟨rfl, h⟩ := slot_inj (by omega) (by omega) hw
      exact Fin.ext h
  have hclosed : ∀ p ∈ rules es, (∀ a ∈ p.1, P a) → ∀ a ∈ p.2, P a := by
    intro p hp h
    simp only [rules, List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap] at hp
    rcases hp with rfl | rfl | ⟨e, he, hp⟩
    · exact (pone (h 1 (by simp))).elim
    · exact (pzero (h 0 (by simp))).elim
    · have vertex {v : ℕ} (hv : v ∈ vs) (hp : p ∈ vertexRules v) :
          ∀ a ∈ p.2, P a := by
        simp only [vertexRules, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨k, _, rfl⟩
        · exact (pmark hv (h _ (by simp))).elim
        · exact (pzero (h 0 (by simp))).elim
      simp only [edgeRules, List.mem_append, List.mem_map] at hp
      rcases hp with (hp | hp) | ⟨k, _, rfl⟩
      · exact vertex (end_left he) hp
      · exact vertex (end_right he) hp
      · have h₁ := pcolor (end_left he) (k := k) (h (slot e.1 k) (by simp))
        have h₂ := pcolor (end_right he) (k := k) (h (slot e.2 k) (by simp))
        exact (hc e he (h₁.symm.trans h₂)).elim
  have hfit := (wellFormed_instance hb).1
  have hS : ¬ IsSuperkey F S :=
    not_superkey_of_missing (fun p hp => (hfit p hp).1) P hclosed
      (fun i hi => (hs i).mp hi) x pzero
  let K := insert x S
  let C := attrClosure F K
  have hx : Has C 0 := ⟨x, subset_attrClosure F K (Finset.mem_insert_self _ _), rfl⟩
  have hmark {v : ℕ} (hv : v ∈ vs) : Has C (slot v 3) := by
    let a : Fin m := ⟨slot v (c v), slot_lt (endpoint_lt hb hv) (by omega)⟩
    have ha : Has C (slot v (c v)) := ⟨a, subset_attrClosure F K
      (Finset.mem_insert_of_mem ((hs a).mpr (Or.inr ⟨v, hv, rfl⟩))), rfl⟩
    refine close_rule (hit_rule hv (c v)) (fun b hb => ?_) (by simp)
      (slot_lt (endpoint_lt hb hv) (by decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hx
    · exact ha
  have hrelease {a : Fin m} (ha : a.val ∈ released) : a ∈ C := by
    apply has_val.mp
    refine close_rule (p := (0 :: marks vs, released)) (by simp [vs, released, rules])
      (fun b hb => ?_) ha a.isLt
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hx
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      exact hmark hv
  have hK : IsSuperkey F K := by
    rw [isSuperkey_iff_attrClosure]
    apply Finset.eq_univ_of_forall
    intro a
    by_cases hx' : a.val = 0
    · exact has_val.mp (hx' ▸ hx)
    by_cases hm : a.val ∈ marks vs
    · obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
      exact has_val.mp (he ▸ hmark hv)
    by_cases hr : a.val ∈ released
    · exact hrelease hr
    · exact subset_attrClosure F K
        (Finset.mem_insert_of_mem ((hs a).mpr (Or.inl ⟨hx', hm, hr⟩)))
  obtain ⟨K', hsub, hkey⟩ := exists_isCandidateKey_subset hK
  refine ⟨K', hkey, x, ?_, rfl⟩
  by_contra hx'
  exact hS (hkey.1.mono fun a ha => (Finset.mem_insert.mp (hsub ha)).resolve_left
    (fun e => hx' (e ▸ ha)))

private theorem proper_of_feasible {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : PrimeAttributeNameFeasible (instanceOf n es)) : ∃ c, ColProper c es := by
  classical
  let m := 4 * n + 2
  let F := deps m (rules es)
  let vs := endpoints es
  let y : Fin m := ⟨1, by dsimp [m]; omega⟩
  obtain ⟨K, hk, x, hx, hx0⟩ := h
  change IsCandidateKey F K at hk
  change x.val = 0 at hx0
  let C := attrClosure F (K.erase x)
  let P : ℕ → Prop := Has C
  have hzero : ¬ P 0 := by
    intro h0
    have hxC : x ∈ C := has_val.mp (hx0 ▸ h0)
    have hs : K ⊆ C := by
      intro i hi
      by_cases hix : i = x
      · subst i
        exact hxC
      · exact subset_attrClosure F (K.erase x) (Finset.mem_erase.mpr ⟨hix, hi⟩)
    exact hk.2 _ (Finset.erase_ssubset hx)
      ((derives_attrClosure F _).trans (hk.1.mono hs))
  have hone : ¬ P 1 := fun h1 => hzero
    (close_rule (p := ([1], [0])) (by simp [rules]) (by simpa using h1)
      (by simp) (by dsimp [m]; omega))
  have hmark {v : ℕ} (hv : v ∈ vs) : ¬ P (slot v 3) := fun hm => hzero
    (close_rule (marker_rule hv) (by simpa using hm) (by simp) (by dsimp [m]; omega))
  have noConflict {e : Edge} (he : e ∈ es) (k : Fin 3) :
      P (slot e.1 k) → P (slot e.2 k) → False := by
    intro h1 h2
    exact hzero (close_rule (conflict_rule he k) (by simpa using And.intro h1 h2)
      (by simp) (by dsimp [m]; omega))
  let Hit (v : ℕ) := ∃ k : Fin 3, P (slot v k)
  have allHit (v : ℕ) (hv : v ∈ vs) : Hit v := by
    by_contra hmiss
    let Q (a : ℕ) : Prop :=
      P a ∨ a = 0 ∨ ∃ w ∈ vs, a = slot w 3 ∧ Hit w
    have qcolor {w : ℕ} {k : Fin 3} (hq : Q (slot w k)) : P (slot w k) := by
      rcases hq with hp | h0 | ⟨u, _, hu, _⟩
      · exact hp
      · unfold slot at h0
        omega
      · have := (slot_inj (by omega) (by decide) hu).2
        omega
    have qmissing : ¬ Q (slot v 3) := by
      rintro (hp | h0 | ⟨w, _, he, hh⟩)
      · exact hmark hv hp
      · simp [slot] at h0
      · have := (slot_inj (by decide) (by decide) he).1
        exact hmiss (this.symm ▸ hh)
    have qzero : Q 0 := Or.inr (Or.inl rfl)
    have qclosed : ∀ p ∈ rules es, (∀ a ∈ p.1, Q a) → ∀ a ∈ p.2, Q a := by
      intro p hp hl
      simp only [rules, List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap] at hp
      rcases hp with rfl | rfl | ⟨e, he, hp⟩
      · simpa using qzero
      · exact (qmissing (hl _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hv)))).elim
      · have vertex {w : ℕ} (hw : w ∈ vs) (hp : p ∈ vertexRules w) :
            ∀ a ∈ p.2, Q a := by
          simp only [vertexRules, List.mem_cons, List.mem_map] at hp
          rcases hp with rfl | ⟨k, _, rfl⟩
          · simpa using qzero
          · simpa using (Or.inr (Or.inr ⟨w, hw, rfl,
                ⟨k, qcolor (hl _ (by simp))⟩⟩) : Q (slot w 3))
        simp only [edgeRules, List.mem_append, List.mem_map] at hp
        rcases hp with (hp | hp) | ⟨k, _, rfl⟩
        · exact vertex (end_left he) hp
        · exact vertex (end_right he) hp
        · simpa using qzero
    have hy : ¬ Q y.val := by
      rintro (hp | h0 | ⟨w, _, he, _⟩)
      · exact hone hp
      · cases h0
      · change 1 = slot w 3 at he
        unfold slot at he
        omega
    have hstart : ∀ i ∈ K, Q i.val := by
      intro i hi
      by_cases hix : i = x
      · exact Or.inr (Or.inl (hix ▸ hx0))
      · exact Or.inl (has_val.mpr (subset_attrClosure F (K.erase x)
          (Finset.mem_erase.mpr ⟨hix, hi⟩)))
    exact not_superkey_of_missing (fun p hp => ((wellFormed_instance hb).1 p hp).1)
      Q qclosed hstart y hy hk.1
  let c (v : ℕ) : Fin 3 := if hv : v ∈ vs then (allHit v hv).choose else 0
  have hselected {v : ℕ} (hv : v ∈ vs) : P (slot v (c v)) := by
    simpa only [c, dite_eq_left hv] using (allHit v hv).choose_spec
  refine ⟨c, fun e he heq => noConflict he (c e.1) (hselected (end_left he)) ?_⟩
  rw [heq]
  exact hselected (end_right he)

/-! ### Polynomial-time encoding of the dependencies -/

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.Karp.EmitSS (U)
open MetaMathlibExt.TM2Program (cnt)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory Computability Function

private abbrev Word := List Bool

private theorem poly_length : IsPolyTime (fun w : Word => encodeNat w.length) := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := .A) (cO := .O) (gX := fun _ => U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro w
  let S : (k : EmitSS.K) → List (EmitSS.Γ k) :=
    Function.update (fun _ => []) .A (w.map fun _ => U)
  have hA : S .A = cnt U w.length := by simp [S, cnt]
  obtain ⟨v, T, hrun, hout, _⟩ := UnaryNat.run_raw w.length [] false S hA
    (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, T, by simpa only [S, UnaryNat.component, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using hrun, by simpa using hout⟩

private theorem poly_slot {f : Word → Word} (hf : IsPolyTime f) (k : ℕ) :
    IsPolyTime (fun s => encodeNat (slot (f s).length k)) := by
  have h := (hf.comp (polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C (k + 2)))).comp
    poly_length
  convert h using 1
  funext s
  simp [Function.comp_apply, slot, Nat.add_assoc]

private theorem code_append {α : Type} [BitstringEncoding α] (a b : List α) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem poly_cons_code {α : Type} [BitstringEncoding α] {a : Word → α}
    {as : Word → List α} (ha : IsPolyTime (fun s => bitEncode (a s)))
    (hs : IsPolyTime (fun s => bitEncode (as s))) :
    IsPolyTime (fun s => bitEncode (a s :: as s)) :=
  polyPack ha hs

private theorem poly_prod_code {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : Word → α} {b : Word → β}
    (ha : IsPolyTime (fun s => bitEncode (a s))) (hb : IsPolyTime (fun s => bitEncode (b s))) :
    IsPolyTime (fun s => bitEncode (a s, b s)) :=
  polyPack ha hb

private def rightFrame (s : Word) : Word := firstFrame (afterFrame s)

private theorem poly_rightFrame : IsPolyTime rightFrame :=
  polyAfterFrame.comp polyFirstFrame

private def readEdge (s : Word) : Edge :=
  ((firstFrame s).length, (rightFrame s).length)

private theorem poly_palette {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime (fun s => bitEncode (palette (f s).length)) :=
  poly_cons_code (poly_slot hf 0) (poly_cons_code (poly_slot hf 1)
    (poly_cons_code (poly_slot hf 2) (polyConst [])))

private theorem poly_vertexRules {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime (fun s => bitEncode (vertexRules (f s).length)) := by
  have pzero : IsPolyTime (fun _ : Word => bitEncode ([0] : List ℕ)) := polyConst _
  have psingle (k : ℕ) : IsPolyTime (fun s => bitEncode ([slot (f s).length k] : List ℕ)) :=
    poly_cons_code (poly_slot hf k) (polyConst [])
  have pmark := psingle 3
  have phit (k : ℕ) :
      IsPolyTime (fun s => bitEncode ([0, slot (f s).length k], [slot (f s).length 3])) :=
    poly_prod_code (poly_cons_code (polyConst (bitEncode (0 : ℕ))) (psingle k)) pmark
  exact poly_cons_code (poly_prod_code pmark pzero) (poly_cons_code (phit 0)
    (poly_cons_code (phit 1) (poly_cons_code (phit 2) (polyConst []))))

private theorem poly_edgeRules : IsPolyTime (fun s => bitEncode (edgeRules (readEdge s))) := by
  have pair (k : ℕ) :
      IsPolyTime (fun s => bitEncode ([slot (readEdge s).1 k, slot (readEdge s).2 k], [0])) :=
    poly_prod_code (poly_cons_code (poly_slot polyFirstFrame k)
      (poly_cons_code (poly_slot poly_rightFrame k) (polyConst [])))
      (polyConst (bitEncode ([0] : List ℕ)))
  have p : IsPolyTime (fun s => bitEncode (colors.map fun (k : Fin 3) =>
      ([slot (readEdge s).1 k, slot (readEdge s).2 k], [0]))) :=
    poly_cons_code (pair 0) (poly_cons_code (pair 1)
      (poly_cons_code (pair 2) (polyConst [])))
  simpa only [edgeRules, code_append, readEdge] using
    polyAppend (polyAppend (poly_vertexRules polyFirstFrame) (poly_vertexRules poly_rightFrame)) p

private def edgeInput (es : List Edge) : Word :=
  es.flatMap fun e => delimit (List.replicate e.1 true) ++ delimit (List.replicate e.2 true)

private theorem edgeInput_cons (e : Edge) (es : List Edge) :
    edgeInput (e :: es) =
      delimit (List.replicate e.1 true) ++ (delimit (List.replicate e.2 true) ++ edgeInput es) := by
  simp [edgeInput]

private def frameRuns : Word → Word :=
  List.flatMap fun b => if b then [true, true] else [false]

private theorem poly_frameRuns : IsPolyTime frameRuns := by
  let f (b : Bool) : Word := if b then [true, true] else [false]
  have he (w : Word) : scan (fun (_ : Unit) b => ((), f b)) (fun _ => []) () w =
      frameRuns w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [scan, ih, frameRuns, List.flatMap_cons, f]
  exact (funext he) ▸ polyScan _ _ _

private theorem frameRuns_encode (n : ℕ) (es : List Edge) :
    frameRuns (encodeE n es) = delimit (List.replicate n true) ++ edgeInput es := by
  have run (k : ℕ) (r : Word) :
      frameRuns (List.replicate k true ++ false :: r) =
        delimit (List.replicate k true) ++ frameRuns r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, frameRuns, List.flatMap_cons,
        ↓reduceIte, List.nil_append, delimit] at ih ⊢
      rw [ih]
  rw [encodeE, run]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [edgeInput_cons]
    simpa only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, run] using
      congrArg (fun r => delimit (List.replicate e.1 true) ++
        (delimit (List.replicate e.2 true) ++ r)) ih

-- Store a length budget alongside the remaining records. The budget shrinks as chunks are emitted.
private def buffer (src out : Word) : Word :=
  delimit src ++ (delimit out ++ List.replicate (2050 * src.length) false)

private theorem buffer_len (src out : Word) :
    (buffer src out).length = 2052 * src.length + 2 * out.length + 2 := by
  simp only [buffer, List.length_append, length_delimit, List.length_replicate]
  omega

private theorem poly_buffer {src out : Word → Word} (hs : IsPolyTime src) (ho : IsPolyTime out) :
    IsPolyTime (fun s => buffer (src s) (out s)) := by
  have pad : IsPolyTime (fun s : Word => List.replicate (2050 * s.length) false) := by
    convert polySize (Polynomial.C 2050 * Polynomial.X) using 1
    funext s
    simp
  exact polyPack hs (polyPack ho (hs.comp pad))

private def bufferedPass (emit : Word → Word) (s : Word) : Word :=
  let src := firstFrame s
  let next := afterFrame (afterFrame src)
  let out := firstFrame (afterFrame s)
  let dst := buffer next (out ++ emit src)
  if src ≠ [] ∧ dst.length ≤ s.length then dst else s

private theorem poly_bufferedPass {emit : Word → Word} (he : IsPolyTime emit) :
    IsPolyTime (bufferedPass emit) := by
  have hid : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hdrop := polyAfterFrame.comp polyAfterFrame
  have hd := poly_buffer (polyFirstFrame.comp hdrop)
    (polyAppend (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp he))
  have hle := (polyPair hid hd).comp polyLengthLe
  convert polyIte (polyFirstFrame.comp polyIsEmpty) hid (polyIte hle hd hid) using 1
  funext s
  simp only [bufferedPass, Function.comp_apply, id_eq, decide_eq_true_eq, List.isEmpty_iff, ite_and]
  by_cases hs : firstFrame s = [] <;> simp [hs]

private theorem poly_edge_pass {α : Type} [BitstringEncoding α] (emit : Edge → List α)
    (he : IsPolyTime (fun s => bitEncode (emit (readEdge s))))
    (hb : ∀ e, (bitEncode (emit e)).length ≤ 1026 * (2 * e.1 + 2 * e.2 + 2)) :
    ∃ f : Word → Word, IsPolyTime f ∧
      ∀ es, f (edgeInput es) = bitEncode (es.flatMap emit) := by
  let emitBits (s : Word) := bitEncode (emit (readEdge s))
  let step := bufferedPass emitBits
  have hstep (s : Word) : (bitEncode (step s)).length ≤ (bitEncode s).length + 0 := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step bufferedPass
    dsimp only
    split
    · omega
    · omega
  have hdr := polyAfterFrame.comp polyFirstFrame
  have hid : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  let start (s : Word) := buffer s []
  let loop (s : Word) := step^[(bitEncode s).length + 1] s
  refine ⟨(firstFrame ∘ afterFrame) ∘ loop ∘ start,
    ((poly_buffer hid (polyConst [])).comp ((poly_bufferedPass he).iterate 0 hstep)).comp hdr, ?_⟩
  have hrun (es : List Edge) (k : ℕ) (hk : es.length ≤ k) (out : Word) :
      step^[k] (buffer (edgeInput es) out) =
        buffer [] (out ++ bitEncode (es.flatMap emit)) := by
    induction es generalizing k out with
    | nil =>
      change step^[k] (buffer [] out) = buffer [] (out ++ [])
      rw [List.append_nil]
      apply Function.iterate_fixed
      simp [step, bufferedPass, buffer, firstFrame_delimit]
    | cons e es ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have hlen : (buffer (edgeInput es) (out ++ bitEncode (emit e))).length ≤
            (buffer (edgeInput (e :: es)) out).length := by
          simp only [buffer_len, edgeInput_cons, List.length_append, length_delimit,
            List.length_replicate]
          have := hb e
          omega
        have hnext : step (buffer (edgeInput (e :: es)) out) =
            buffer (edgeInput es) (out ++ bitEncode (emit e)) := by
          have hne : edgeInput (e :: es) ≠ [] := by
            rw [edgeInput_cons]
            exact List.ne_nil_of_length_pos (by simp)
          have htail : afterFrame (afterFrame (edgeInput (e :: es))) = edgeInput es := by
            simp only [edgeInput_cons, afterFrame_delimit]
          have hread : readEdge (edgeInput (e :: es)) = e := by
            simp [readEdge, rightFrame, edgeInput_cons]
          have hsrc : firstFrame (buffer (edgeInput (e :: es)) out) = edgeInput (e :: es) := by
            simp only [buffer, firstFrame_delimit]
          have hout : firstFrame (afterFrame (buffer (edgeInput (e :: es)) out)) = out := by
            simp only [buffer, afterFrame_delimit, firstFrame_delimit]
          simp [step, bufferedPass, emitBits, hsrc, htail, hout, hread, hne, hlen]
        rw [Function.iterate_succ_apply, hnext, ih k (by simpa using hk),
          List.flatMap_cons, code_append, List.append_assoc]
  have hsize (es : List Edge) : es.length ≤ (edgeInput es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeInput_cons, List.length_append, length_delimit, List.length_cons]
      omega
  intro es
  have hcount : es.length ≤ (bitEncode (buffer (edgeInput es) [])).length + 1 := by
    rw [length_bitEncode_bits, buffer_len]
    have := hsize es
    omega
  change firstFrame (afterFrame (step^[(bitEncode (buffer (edgeInput es) [])).length + 1]
    (buffer (edgeInput es) []))) = _
  rw [hrun es _ hcount]
  simp only [List.nil_append, buffer, afterFrame_delimit, firstFrame_delimit]

private theorem code_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem code_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem fin_three_two : ((2 : Fin 3) : ℕ) = 2 := rfl

private theorem code_zero : bitEncode (0 : ℕ) = [] := rfl

private theorem poly_convert :
    ∃ f : Word → Word, IsPolyTime f ∧
      ∀ n es, f (encodeE n es) = bitEncode (instanceOf n es) := by
  let m (e : Edge) := [slot e.1 3, slot e.2 3]
  let p (e : Edge) := palette e.1 ++ palette e.2
  have pm : IsPolyTime (fun s => bitEncode (m (readEdge s))) :=
    poly_cons_code (poly_slot polyFirstFrame 3)
      (poly_cons_code (poly_slot poly_rightFrame 3) (polyConst []))
  have pp : IsPolyTime (fun s => bitEncode (p (readEdge s))) := by
    simpa only [p, code_append, readEdge] using
      polyAppend (poly_palette polyFirstFrame) (poly_palette poly_rightFrame)
  have hsize (v k : ℕ) : (bitEncode (slot v k)).length ≤ 4 * v + k + 2 :=
    EmitSS.encodeNat_length_le (slot v k)
  have bound (e : Edge) : (bitEncode (edgeRules e)).length ≤ 1026 * (2 * e.1 + 2 * e.2 + 2) := by
    have h₁ := hsize e.1 0
    have h₂ := hsize e.1 1
    have h₃ := hsize e.1 2
    have h₄ := hsize e.1 3
    have h₅ := hsize e.2 0
    have h₆ := hsize e.2 1
    have h₇ := hsize e.2 2
    have h₈ := hsize e.2 3
    simp only [edgeRules, vertexRules, colors, List.map_cons, List.map_nil, code_append,
      code_prod, bitEncode_cons, code_nil, code_zero, List.length_nil, List.length_append,
      length_delimit, Fin.val_zero, Fin.val_one, fin_three_two]
    omega
  obtain ⟨fm, hfm, em⟩ := poly_edge_pass m pm (fun e => by
    simp only [m, bitEncode_cons, code_nil, List.length_nil, List.length_append, length_delimit]
    have h₁ := hsize e.1 3
    have h₂ := hsize e.2 3
    omega)
  obtain ⟨fp, hfp, ep⟩ := poly_edge_pass p pp (fun e => by
    have h₁ := hsize e.1 0
    have h₂ := hsize e.1 1
    have h₃ := hsize e.1 2
    have h₄ := hsize e.2 0
    have h₅ := hsize e.2 1
    have h₆ := hsize e.2 2
    simp only [p, palette, colors, List.map_cons, List.map_nil, code_append,
      bitEncode_cons, code_nil, List.length_nil, List.length_append, length_delimit,
      Fin.val_zero, Fin.val_one, fin_three_two]
    omega)
  obtain ⟨fe, hfe, ee⟩ := poly_edge_pass edgeRules poly_edgeRules bound
  have hn : IsPolyTime (fun s => encodeNat (slot (firstFrame s).length 0)) :=
    poly_slot polyFirstFrame 0
  have hm := polyAfterFrame.comp hfm
  have hp := polyAfterFrame.comp hfp
  have he := polyAfterFrame.comp hfe
  have hleft := polyAppend (polyConst (delimit (encodeNat 0))) hm
  have hbody := polyPack hleft (polyAppend (polyConst (delimit (encodeNat 1))) hp)
  have hpre := polyConst (delimit (bitEncode (([1], [0]) : Rule)))
  have hout := polyPack hn (polyPack (polyAppend hpre (polyPack hbody he))
    (polyConst (encodeNat 0)))
  refine ⟨_, poly_frameRuns.comp hout, ?_⟩
  intro n es
  have mark_eq : es.flatMap m = marks (endpoints es) := by
    simp only [m, marks, endpoints, List.map_flatMap, List.map_cons, List.map_nil]
  have palette_eq : es.flatMap p = (endpoints es).flatMap palette := by
    simp only [p, endpoints, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  simp only [Function.comp_apply, frameRuns_encode, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, em, ep, ee, mark_eq, palette_eq]
  rfl

/-- **SAT reduces to PRIME ATTRIBUTE NAME.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR28]; Lucchesi and Osborn
(1978). -/
public theorem satDec_polyManyOneRed_primeAttributeName :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec primeAttributeNameDec := by
  obtain ⟨f, hf, hfencode⟩ := poly_convert
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, henc, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hbounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, henc, hfencode, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hbounds, colorable_iff_exists_colProper hb]
  simp only [primeAttributeNameDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_instance hbounds, true_and]
  exact ⟨fun ⟨c, hc⟩ => feasible_of_proper hbounds hc, proper_of_feasible hbounds⟩

end MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName
