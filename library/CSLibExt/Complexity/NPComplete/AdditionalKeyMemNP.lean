/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AdditionalKeyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Databases.ClosureCertificates
import Mathlib.Data.List.Flatten

/-!
# ADDITIONAL KEY belongs to NP

A certificate lists the attribute names of a new key. Every yes-instance has an accepted
certificate obtained by filtering the scheme list, whose encoding is no longer than that of the
instance. The verifier tests the proposed key and every given key by computing attribute closures,
first of the key and then of the key with each single attribute omitted. It never enumerates the
universe of attributes, whose size is encoded in binary.

One round of the closure computation appends the right side of every dependency whose left side is
known. Each round either makes the right side of a further dependency known or starts from a
closed list, so as many rounds as there are dependencies suffice. A round appends at most as many
bits as the dependencies take, which keeps the lists polynomially long, independently of the
number of possible attribute names.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AdditionalKey

open MetaMathlibExt BitstringEncoding Cslib.Databases
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Dependencies := List (List ℕ × List ℕ)

/-! ### Computing attribute closures -/

/-- Append to `S` the right side of every dependency in `D` whose left side lies in `S`. -/
private def grow (D : Dependencies) (S : List ℕ) : List ℕ :=
  S ++ D.flatMap fun d => if d.1.all fun a => decide (a ∈ S) then d.2 else []

private theorem mem_grow {D : Dependencies} {S : List ℕ} {a : ℕ} :
    a ∈ grow D S ↔ a ∈ S ∨ ∃ d ∈ D, d.1 ⊆ S ∧ a ∈ d.2 := by
  simp [grow, List.mem_ite_nil_right, List.subset_def]

/-- As many rounds of `grow` as there are dependencies. -/
private def closure (D : Dependencies) (S : List ℕ) : List ℕ := (grow D)^[D.length] S

private theorem subset_closure {D : Dependencies} {S : List ℕ} : S ⊆ closure D S := by
  unfold closure
  induction D.length with
  | zero => exact List.Subset.refl _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact List.Subset.trans ih (List.subset_append_left _ _)

/-- The closure contains the right side of every dependency whose left side it contains. -/
private theorem closure_closed (D : Dependencies) (S : List ℕ) :
    ∀ d ∈ D, d.1 ⊆ closure D S → d.2 ⊆ closure D S := by
  -- After `t` rounds the list is closed or contains at least `t` right sides.
  have key (t : ℕ) : (∀ d ∈ D, d.1 ⊆ (grow D)^[t] S → d.2 ⊆ (grow D)^[t] S) ∨
      t ≤ D.countP fun d => decide (d.2 ⊆ (grow D)^[t] S) := by
    induction t with
    | zero => exact .inr (Nat.zero_le _)
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      generalize (grow D)^[t] S = T at ih ⊢
      have hT : T ⊆ grow D T := List.subset_append_left _ _
      by_cases hc : ∀ d ∈ D, d.1 ⊆ T → d.2 ⊆ T
      · have : grow D T ⊆ T := fun a ha =>
          (mem_grow.mp ha).elim id fun ⟨d, hd, hl, hr⟩ => hc d hd hl hr
        exact .inl fun d hd hl => List.Subset.trans (hc d hd (List.Subset.trans hl this)) hT
      · push Not at hc
        obtain ⟨d, hd, hl, hr⟩ := hc
        have hr' : d.2 ⊆ grow D T := fun a ha => mem_grow.mpr (.inr ⟨d, hd, hl, ha⟩)
        have mono (L : Dependencies) : L.countP (fun d => decide (d.2 ⊆ T)) ≤
            L.countP fun d => decide (d.2 ⊆ grow D T) :=
          List.countP_mono_left fun d _ h => by
            simpa using List.Subset.trans (of_decide_eq_true h) hT
        obtain ⟨L, M, he⟩ := List.append_of_mem hd
        have hL := mono L
        have hM := mono M
        have ih := ih.resolve_left fun h => hr (h d hd hl)
        generalize grow D T = T' at *
        subst he
        simp only [List.countP_append, List.countP_cons, hr, hr', decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte] at ih ⊢
        omega
  rcases key D.length with h | h
  · exact h
  · intro d hd _
    simpa [closure] using List.countP_eq_length.mp (le_antisymm List.countP_le_length h) d hd

variable {n : ℕ} {D : Dependencies} {R : List ℕ}

private theorem mem_attrs {l : List ℕ} {a : Fin n} : a ∈ attrs n l ↔ a.val ∈ l := by
  simp [attrs]

private theorem attrs_mono {l m : List ℕ} (h : l ⊆ m) : attrs n l ⊆ attrs n m :=
  fun _ ha => mem_attrs.mpr (h (mem_attrs.mp ha))

private theorem attrs_subset {l m : List ℕ} (h : ∀ a ∈ l, a < n) :
    attrs n l ⊆ attrs n m ↔ l ⊆ m :=
  ⟨fun H a ha => mem_attrs.mp (@H ⟨a, h a ha⟩ (mem_attrs.mpr ha)), attrs_mono⟩

/-- The names in `R` all lie in the closure of `S`. -/
private def reaches (D : Dependencies) (R S : List ℕ) : Bool :=
  R.all fun a => decide (a ∈ closure D S)

/-- For dependencies and a scheme `R` on the names below `n`, `reaches` tests derivability. -/
private theorem reaches_iff (hD : ∀ p ∈ D, (∀ a ∈ p.1, a < n) ∧ ∀ a ∈ p.2, a < n)
    (hR : ∀ a ∈ R, a < n) {S : List ℕ} :
    reaches D R S = true ↔ Derives (deps n D) ⟨attrs n S, attrs n R⟩ := by
  have mem {g : FD (Fin n)} : g ∈ deps n D ↔ ∃ p ∈ D, ⟨attrs n p.1, attrs n p.2⟩ = g := by
    simp [deps]
  have he : attrClosure (deps n D) (attrs n S) = attrs n (closure D S) := by
    refine (attrClosure_subset_of_closed (attrs_mono subset_closure) fun g hg hl => ?_).antisymm ?_
    · obtain ⟨p, hp, rfl⟩ := mem.mp hg
      exact (attrs_subset (hD p hp).2).mpr
        (closure_closed D S p hp ((attrs_subset (hD p hp).1).mp hl))
    · unfold closure
      induction D.length with
      | zero => exact subset_attrClosure _ _
      | succ t ih =>
        intro a ha
        rw [Function.iterate_succ_apply', mem_attrs, mem_grow] at ha
        obtain ha | ⟨p, hp, hl, ha⟩ := ha
        · exact ih (mem_attrs.mpr ha)
        · exact rhs_subset_attrClosure (mem.mpr ⟨p, hp, rfl⟩) ((attrs_mono hl).trans ih)
            (mem_attrs.mpr ha)
  rw [derives_iff_subset_attrClosure, he, attrs_subset hR]
  simp [reaches, List.subset_def]

/-! ### The check -/

/-- The list `k` names a key for the scheme `R`: it lies in `R`, its closure contains `R`, and no
closure of `k` with one name omitted does. -/
private def isKey (D : Dependencies) (R k : List ℕ) : Bool :=
  k.all (fun a => decide (a ∈ R)) && reaches D R k &&
    k.all fun a => !reaches D R (k.filter fun b => !decide (b = a))

/-- For dependencies and a scheme `R` on the names below `n`, `isKey` tests that the names in `k`
are below `n` and form a key. -/
private theorem isKey_iff (hD : ∀ p ∈ D, (∀ a ∈ p.1, a < n) ∧ ∀ a ∈ p.2, a < n)
    (hR : ∀ a ∈ R, a < n) {k : List ℕ} :
    isKey D R k = true ↔ (∀ a ∈ k, a < n) ∧ IsKey (deps n D) (attrs n R) (attrs n k) := by
  have hs : (∀ a ∈ k, a ∈ R) → ∀ a ∈ k, a < n := fun h a ha => hR a (h a ha)
  have he (a : Fin n) : attrs n (k.filter fun b => !decide (b = a.val)) = (attrs n k).erase a := by
    ext b
    simp [mem_attrs, Fin.ext_iff, and_comm]
  simp only [isKey, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, reaches_iff hD hR,
    Bool.not_eq_true', ← Bool.not_eq_true, IsKey, isSchemeKey_iff, and_assoc]
  constructor
  · rintro ⟨h, hd, hm⟩
    refine ⟨hs h, (attrs_subset (hs h)).mpr h, hd, fun a ha => ?_⟩
    rw [← he]
    exact hm a (mem_attrs.mp ha)
  · rintro ⟨hk, h, hd, hm⟩
    refine ⟨(attrs_subset hk).mp h, hd, fun a ha => ?_⟩
    rw [he ⟨a, hk a ha⟩]
    exact hm _ (mem_attrs.mpr ha)

/-- The check of a certificate `z.2` against a decoded instance `z.1` on `n` names: the dependencies
and the scheme use names below `n`, every given list names a key that is another set than the names
in `z.2`, and `z.2` names a key. -/
private def check (z : AdditionalKeyInstance × List ℕ) : Bool :=
  z.1.2.1.all (fun p =>
      p.1.all (fun a => decide (a < z.1.1)) && p.2.all fun a => decide (a < z.1.1)) &&
    z.1.2.2.1.all (fun a => decide (a < z.1.1)) &&
    z.1.2.2.2.all (fun k => isKey z.1.2.1 z.1.2.2.1 k &&
      !(k.all (fun a => decide (a ∈ z.2)) && z.2.all fun a => decide (a ∈ k))) &&
    isKey z.1.2.1 z.1.2.2.1 z.2

private theorem check_iff {i : AdditionalKeyInstance} {l : List ℕ} :
    check (i, l) = true ↔ WellFormed i ∧ (∀ a ∈ l, a < i.1) ∧
      IsKey (deps i.1 i.2.1) (attrs i.1 i.2.2.1) (attrs i.1 l) ∧
      attrs i.1 l ∉ i.2.2.2.map (attrs i.1) := by
  obtain ⟨n, D, R, K⟩ := i
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc,
    Bool.not_eq_true', ← Bool.not_eq_true]
  refine and_congr_right fun hD => and_congr_right fun hR => ?_
  rw [isKey_iff hD hR]
  have he (hl : ∀ a ∈ l, a < n) {k : List ℕ} (hk : ∀ a ∈ k, a < n) :
      attrs n k = attrs n l ↔ (∀ a ∈ k, a ∈ l) ∧ ∀ a ∈ l, a ∈ k :=
    le_antisymm_iff.trans (and_congr (attrs_subset hk) (attrs_subset hl))
  constructor
  · rintro ⟨hK, hl, hkey⟩
    have hK' (k) (hk : k ∈ K) := (isKey_iff hD hR).mp (hK k hk).1
    refine ⟨hK', hl, hkey, fun h => ?_⟩
    obtain ⟨k, hk, h⟩ := List.mem_map.mp h
    exact (hK k hk).2 ((he hl (hK' k hk).1).mp h)
  · rintro ⟨hK, hl, hkey, hnew⟩
    exact ⟨fun k hk => ⟨(isKey_iff hD hR).mpr (hK k hk),
      fun h => hnew (List.mem_map.mpr ⟨k, hk, (he hl (hK k hk).1).mpr h⟩)⟩, hl, hkey⟩

/-! ### Polynomial running time -/

private theorem length_grow_le (D : Dependencies) (S : List ℕ) :
    (bitEncode (grow D S)).length ≤ (bitEncode S).length + (bitEncode D).length := by
  rw [grow, PolyRaw.encode_append, List.length_append]
  refine Nat.add_le_add_left ?_ _
  induction D with
  | nil => exact le_rfl
  | cons d D ih =>
    have := PolyRaw.length_encode_snd_le d
    rw [List.flatMap_cons, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append,
      List.length_append, length_delimit]
    split
    · omega
    · simp only [PolyRaw.encode_nil, List.length_nil]
      omega

private theorem polyClosure : PolyRaw fun x : Dependencies × List ℕ => closure x.1 x.2 := by
  refine PolyRaw.iterate_ctx (g := fun x : Dependencies × List ℕ => grow x.1) PolyRaw.snd
    PolyRaw.fst (by unfold grow; fun_prop) (Polynomial.X + Polynomial.X * Polynomial.X)
    fun ⟨D, S⟩ t ht => ?_
  have hi : (bitEncode ((grow D)^[t] S)).length ≤
      (bitEncode S).length + t * (bitEncode D).length := by
    clear ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', Nat.succ_mul]
      have := length_grow_le D ((grow D)^[t] S)
      omega
  have hD := PolyRaw.length_encode_fst_le (D, S)
  have hS := PolyRaw.length_encode_snd_le (D, S)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  exact hi.trans (Nat.add_le_add hS (Nat.mul_le_mul
    ((ht.trans (PolyRaw.length_le_encode_list D)).trans hD) hD))

private theorem polyCheck : PolyRaw check := by
  have hr {α : Type} [BitstringEncoding α] {D : α → Dependencies} {R S : α → List ℕ}
      (hD : PolyRaw D) (hR : PolyRaw R) (hS : PolyRaw S) :
      PolyRaw fun a => reaches (D a) (R a) (S a) := by
    have := PolyRaw.comp (PolyRaw.pair hD hS) polyClosure
    exact PolyRaw.all_comp (p := fun a b => decide (b ∈ closure (D a) (S a))) hR
      (PolyRaw.decide_mem PolyRaw.snd (PolyRaw.comp PolyRaw.fst this))
  unfold check isKey
  fun_prop

/-! ### Certificate size and membership -/

/-- A well-formed yes-instance has an accepted certificate whose encoding is no longer than that of
the instance. It selects occurrences from the scheme rather than enumerating all names. -/
private theorem complete {i : AdditionalKeyInstance} (hw : WellFormed i)
    (hf : AdditionalKeyFeasible i) :
    ∃ l : List ℕ, check (i, l) = true ∧ (bitEncode l).length ≤ (bitEncode i).length := by
  obtain ⟨K, hs, hnew, hd, hm⟩ := hf
  let l := i.2.2.1.filter fun a => decide (a ∈ K.image Fin.val)
  have he : attrs i.1 l = K := by
    ext j
    simp only [l, mem_attrs, List.mem_filter, decide_eq_true_eq, Finset.mem_image, Fin.val_inj,
      exists_eq_right]
    exact and_iff_right_of_imp fun hj => mem_attrs.mp (hs hj)
  refine ⟨l, check_iff.mpr ⟨hw, fun a ha => hw.2.1 a (List.mem_of_mem_filter ha), ?_⟩, ?_⟩
  · rw [he]
    exact ⟨⟨hs, hd, hm⟩, hnew⟩
  · have hl : (bitEncode l).length ≤ (bitEncode i.2.2.1).length :=
      ((List.filter_sublist.map bitEncode).map delimit).flatten.length_le
    exact hl.trans ((PolyRaw.length_encode_fst_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)))

/-- **ADDITIONAL KEY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem additionalKey_mem_NP :
    additionalKeyDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (α := AdditionalKeyInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cl cl))
      (polyCanonical_prod cl (polyCanonical_list cl))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dl dl))
      (polyDecodable_prod dl (polyDecodable_list dl))))
    cl dl (P := fun i => WellFormed i ∧ AdditionalKeyFeasible i) (fun x => ?_) polyCheck
    (fun i l h => ?_) Polynomial.X fun i h => ?_
  · cases h : bitDecode (α := AdditionalKeyInstance) x <;> simp [additionalKeyDec, h]
  · obtain ⟨hw, -, ⟨hs, hd, hm⟩, hnew⟩ := check_iff.mp h
    exact ⟨hw, attrs i.1 l, hs, hnew, hd, hm⟩
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.AdditionalKey
