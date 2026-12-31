/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HornCoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.OfFn

/-!
# HORN CORE belongs to NP

The certificate lists the selected rows, not a formula. A family of assignments on `n` variables
is Horn representable exactly when it is closed under pairwise conjunction. For each excluded
assignment, the least selected assignment above it, if one exists, supplies the head of a
separating clause. The verifier need not construct these clauses.

On a decoded instance `(n, M, k)`, the verifier checks that the rows of `M` are distinct and
have length `n`, that `k` is positive, and that the certificate lists at least `k` rows
of `M` without repetition and is closed under pairwise conjunction. Filtering `M` puts
any passing selection in input order. For a well-formed, feasible instance, completeness uses
a sublist of `M` whose encoding is no longer than the canonical encoding of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HornCore

open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.Horn
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_sublist)

/-! ### Separating an excluded assignment -/

private abbrev Rows := List (List Bool)

private theorem zip_and_ofFn {n : ℕ} (a b : Fin n → Bool) :
    List.zipWith Bool.and (List.ofFn a) (List.ofFn b) = List.ofFn (a ⊓ b) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_zipWith, List.getElem_ofFn, Pi.inf_apply]
  exact (by decide : ∀ x y : Bool, (x && y) = x ⊓ y) _ _

-- A positive head is needed only if there is a selected extension of `a`. In that case a
-- minimal extension is least, since its meet with any other extension is still an extension.
private theorem separating_head {n : ℕ} {S : Set (Fin n → Bool)}
    (closed : ∀ b ∈ S, ∀ c ∈ S, b ⊓ c ∈ S) {a : Fin n → Bool} (ha : a ∉ S) :
    ∃ t : List (Fin n), (∀ i ∈ t, ∀ j ∈ t, i = j) ∧ (∀ i ∈ t, a i = false) ∧
      ∀ b ∈ S, a ≤ b → ∃ i ∈ t, b i = true := by
  let U := {b ∈ S | a ≤ b}
  by_cases h : U.Nonempty
  · obtain ⟨b, ⟨hb, hab⟩, hmin⟩ := U.toFinite.exists_minimal h
    have hba : ¬b ≤ a := fun h' => ha ((le_antisymm h' hab) ▸ hb)
    simp only [Pi.le_def, Bool.le_iff_imp, not_forall, exists_prop, Bool.not_eq_true] at hba
    obtain ⟨i, hbi, hai⟩ := hba
    refine ⟨[i], by simp, by simp [hai], fun c hc hac => ⟨i, by simp, ?_⟩⟩
    have hbc : b ≤ b ⊓ c := hmin ⟨closed b hb c hc, le_inf hab hac⟩ inf_le_left
    exact Bool.le_iff_imp.mp ((hbc.trans inf_le_right) i) hbi
  · exact ⟨[], by simp, by simp, fun b hb hab => (h ⟨b, hb, hab⟩).elim⟩

private theorem representable {n : ℕ} {M : Rows}
    (closed : ∀ b : Fin n → Bool, List.ofFn b ∈ M → ∀ c : Fin n → Bool, List.ofFn c ∈ M →
      List.ofFn (b ⊓ c) ∈ M) : ∃ φ, IsHornModelSet n M φ := by
  classical
  let S := {b : Fin n → Bool | List.ofFn b ∈ M}
  let Out := {a : Fin n → Bool // a ∉ S}
  choose t ht hfalse hforce using fun a : Out => separating_head (S := S) closed a.property
  let clause (a : Out) : CNFClause :=
    ((Finset.univ.filter fun i => a.val i).toList.map fun i => (i.val, false)) ++
      ((t a).map fun i => (i.val, true))
  have mem (a : Out) (l : ℕ × Bool) : l ∈ clause a ↔
      (∃ i, a.val i = true ∧ (i.val, false) = l) ∨ (∃ i ∈ t a, (i.val, true) = l) := by
    simp [clause]
  refine ⟨Finset.univ.toList.map clause, ?_, ?_, ?_⟩
  · intro C hC l hl m hm hl' hm'
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hC
    rcases (mem a l).mp hl with ⟨i, -, rfl⟩ | ⟨i, hi, rfl⟩
    · contradiction
    rcases (mem a m).mp hm with ⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩
    · contradiction
    rw [ht a i hi j hj]
  · intro C hC l hl
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hC
    rcases (mem a l).mp hl with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> exact i.isLt
  · intro b
    constructor
    · intro h
      by_contra hb
      let a : Out := ⟨b, hb⟩
      obtain ⟨l, hl, hs⟩ := h (clause a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
      rcases (mem a l).mp hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · change b i = true at hi
        simp [CNFLiteral.Satisfies, extend, hi] at hs
      · have hi' : b i = false := hfalse a i hi
        simp [CNFLiteral.Satisfies, extend, hi'] at hs
    · intro hb C hC
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hC
      by_cases hab : a.val ≤ b
      · obtain ⟨i, hi, hbi⟩ := hforce a b hb hab
        exact ⟨_, (mem a _).mpr (.inr ⟨i, hi, rfl⟩), by simp [CNFLiteral.Satisfies, extend, hbi]⟩
      · simp only [Pi.le_def, Bool.le_iff_imp, not_forall, exists_prop, Bool.not_eq_true] at hab
        obtain ⟨i, hi, hbi⟩ := hab
        exact ⟨_, (mem a _).mpr (.inl ⟨i, hi, rfl⟩), by simp [CNFLiteral.Satisfies, extend, hbi]⟩

/-- A list of rows of length `n` is the model set of some Horn formula on `n` variables if and
only if it contains the pointwise conjunction of every two of its rows. -/
theorem exists_isHornModelSet_iff {n : ℕ} {M : List (List Bool)}
    (hlen : ∀ x ∈ M, x.length = n) :
    (∃ φ, IsHornModelSet n M φ) ↔ ∀ x ∈ M, ∀ y ∈ M, List.zipWith Bool.and x y ∈ M := by
  constructor
  · rintro ⟨φ, horn, -, models⟩ x hx y hy
    have row (r : List Bool) (hr : r.length = n) : ∃ f : Fin n → Bool, List.ofFn f = r := by
      subst n
      exact ⟨r.get, List.ofFn_get r⟩
    obtain ⟨a, rfl⟩ := row x (hlen x hx)
    obtain ⟨b, rfl⟩ := row y (hlen y hy)
    rw [zip_and_ofFn, ← models]
    intro C hC
    obtain ⟨l, hl, ha⟩ := (models a).mpr hx C hC
    obtain ⟨m, hm, hb⟩ := (models b).mpr hy C hC
    have he (i : ℕ) : extend (a ⊓ b) i = extend a i ⊓ extend b i := by
      unfold extend
      split <;> simp
    simp only [CNFClause.Satisfies, CNFLiteral.Satisfies, he] at ha hb ⊢
    by_cases h : l.2 = false
    · exact ⟨l, hl, by rw [ha, h]; simp⟩
    by_cases k : m.2 = false
    · exact ⟨m, hm, by rw [hb, k]; simp⟩
    have := horn C hC l hl m hm (by simpa using h) (by simpa using k)
    subst m
    exact ⟨l, hl, by rw [ha, hb, inf_idem]⟩
  · intro h
    exact representable fun b hb c hc => by rw [← zip_and_ofFn]; exact h _ hb _ hc

/-! ### The certificate verifier -/

private def verify (q : HornCoreInstance × Rows) : Bool :=
  let i := q.1
  let M := i.2.1
  let T := q.2
  M.all (fun a => decide (a.length = i.1)) && decide (M.dedup = M) && decide (0 < i.2.2) &&
    decide (T.dedup = T) && T.all (fun a => decide (a ∈ M)) && decide (i.2.2 ≤ T.length) &&
    T.all fun x => T.all fun y => decide (List.zipWith Bool.and x y ∈ T)

private theorem verify_iff {i : HornCoreInstance} {T : Rows} :
    verify (i, T) = true ↔ WellFormed i ∧ T.Nodup ∧ T ⊆ i.2.1 ∧ i.2.2 ≤ T.length ∧
      ∀ x ∈ T, ∀ y ∈ T, List.zipWith Bool.and x y ∈ T := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    WellFormed, List.subset_def, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [← List.map_uncurry_zip_eq_zipWith]
  fun_prop

private theorem sound (i : HornCoreInstance) (T : Rows) (h : verify (i, T) = true) :
    WellFormed i ∧ HornCoreFeasible i := by
  obtain ⟨hi, hnd, hsub, hlen, closed⟩ := verify_iff.mp h
  obtain ⟨φ, hhorn, hvars, hmod⟩ :=
    (exists_isHornModelSet_iff fun x hx => hi.1 x (hsub hx)).mpr closed
  let U := i.2.1.filter (fun a => decide (a ∈ T))
  have mem (a : List Bool) : a ∈ U ↔ a ∈ T := by
    simp [U, and_iff_right_of_imp (show a ∈ T → a ∈ i.2.1 from fun ha => hsub ha)]
  exact ⟨hi, U, List.filter_sublist, ⟨φ, hhorn, hvars, fun a => (hmod a).trans (mem _).symm⟩,
    hlen.trans (hnd.length_le_of_subset fun a ha => (mem a).mpr ha)⟩

private theorem complete (i : HornCoreInstance) (h : WellFormed i ∧ HornCoreFeasible i) :
    ∃ T : Rows, verify (i, T) = true ∧ (bitEncode T).length ≤ (bitEncode i).length := by
  obtain ⟨hi, T, hs, hmodel, hk⟩ := h
  have closed := (exists_isHornModelSet_iff fun x hx => hi.1 x (hs.subset hx)).mp hmodel
  refine ⟨T, verify_iff.mpr ⟨hi, hi.2.1.sublist hs, hs.subset, hk, closed⟩,
    (length_bitEncode_sublist hs).trans ?_⟩
  rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
  omega

/-- **HORN CORE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem hornCore_mem_NP :
    hornCoreDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_bool)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HornCoreFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    hc hd ?_ polyVerify sound Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := HornCoreInstance) x <;> simp [hornCoreDec, hx]
  · simpa only [Polynomial.eval_X] using complete

end MetaMathlibExt.Complexity.NPComplete.HornCore
