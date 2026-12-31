/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Databases.ClosureCertificates

/-!
# BOYCE-CODD NORMAL FORM VIOLATION belongs to NP

An instance `(n, F, A')` asks whether the scheme `A'` violates Boyce-Codd normal form for the
dependencies `F` on the attributes `Fin n`
(`CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationDefs`). By
`Cslib.Databases.isBCNF_iff` this holds exactly when some `X ⊆ A'` has an attribute of `A'` outside
its closure `X⁺` and an attribute of `A'` in `X⁺` but not in `X`.

A certificate is a tuple `(X, C, s, t)` of a list `X` of names, a list `C` of pairs `(a, r)` of a
name `a` and a rank `r`, and two names `s` and `t`. Write `Z` for the set of names claimed by
`(X, C)` (`ClosureCertificatesRaw.claimed`): the names in `X` and the first entries of the pairs of
`C`. The check `check` asks that the instance is well formed, that the names of `X`, `s` and `t` are
names of `A'`, that `s ∉ Z`, that `t ∉ X` and `t` is the first entry of a pair of `C`, and that:

* every dependency `(L, R)` of `F` has a name of `L` outside `Z` or every name of `R` in `Z`;
* for every pair `(a, r)` of `C`, some dependency `(L, R)` of `F` has `a ∈ R` and every name of `L`
  in `X` or the first entry of a pair of `C` whose rank is below `r`.

On a well-formed instance the first condition makes the attributes named in `Z` a set that contains
`X` and is closed under `F`, hence contains `X⁺` (`Cslib.Databases.attrClosure_subset_of_closed`),
so `s ∉ X⁺`; the second is a ranked derivation, which gives `a ∈ X⁺` for every pair `(a, r)` of `C`
(`Cslib.Databases.mem_attrClosure_of_ranked`), so `t ∈ X⁺`. These facts about attribute closures
are in `CSLibExt.Databases.ClosureCertificates`; the two conditions are `keepsClaimClosed` and
`rankedStep` of `CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance whose scheme
  violates BCNF, and a well-formed instance whose scheme violates BCNF passes the certificate built
  from a violating set `X`, which pairs every attribute of `X⁺ \ X` named on the right side of a
  dependency with its rank from `Cslib.Databases.exists_attrClosure_rank`. The certificate built
  this way has at most `16 (L + 1)²` bits for a canonical instance encoding of length `L`.
* `boyceCoddNormalFormViolation_mem_NP`: the polynomial-time check on decoded values gives
  membership in NP by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Databases MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw
open PrimeAttributeName (attrs deps mem_attrs mem_deps)

/-! ### The check on decoded instances -/

/-- The certificate `(X, C, s, t)`: a list `X` of names, a list `C` of pairs `(a, r)` of a name and
a rank, and two names `s` and `t`. -/
private abbrev Certificate := List ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- The check of a certificate `(X, C, s, t)` against a decoded instance `(n, F, A')`. -/
private def check : BoyceCoddNormalFormViolationInstance → Certificate → Bool
  | (n, F, S), (X, C, s, t) =>
    (F.all fun p => p.1.all (fun a => decide (a < n)) && p.2.all fun a => decide (a < n)) &&
      S.all (fun a => decide (a < n)) && X.all (fun a => S.contains a) && S.contains s &&
      S.contains t && !claimed X C s && !X.contains t && C.any (fun q => decide (q.1 = t)) &&
      C.all (rankedStep F X C) && F.all (keepsClaimClosed X C)

private theorem check_eq_true {n : ℕ} {F : List (List ℕ × List ℕ)} {S X : List ℕ}
    {C : List (ℕ × ℕ)} {s t : ℕ} :
    check (n, F, S) (X, C, s, t) = true ↔
      WellFormed (n, F, S) ∧ (∀ a ∈ X, a ∈ S) ∧ s ∈ S ∧ t ∈ S ∧ claimed X C s = false ∧ t ∉ X ∧
        (∃ q ∈ C, q.1 = t) ∧ (∀ q ∈ C, rankedStep F X C q = true) ∧
        ∀ p ∈ F, keepsClaimClosed X C p = true := by
  have hX : (!X.contains t) = true ↔ t ∉ X := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, Bool.not_eq_true', List.any_eq_true, hX, and_assoc]

/-- **Soundness.** A passing certificate gives a well-formed instance whose scheme violates
BCNF. -/
private theorem check_sound {n : ℕ} {F : List (List ℕ × List ℕ)} {S : List ℕ} {w : Certificate}
    (h : check (n, F, S) w = true) :
    WellFormed (n, F, S) ∧ BoyceCoddNormalFormViolationFeasible (n, F, S) := by
  obtain ⟨X, C, s, t⟩ := w
  obtain ⟨hwf, hXS, hsS, htS, hsZ, htX, ⟨q₀, hq₀, rfl⟩, hder, hcl⟩ := check_eq_true.mp h
  refine ⟨hwf, ?_⟩
  obtain ⟨hFn, hSn⟩ := hwf
  -- the attributes named in `X` or by a pair of `C`
  let Z : Finset (Fin n) := Finset.univ.filter fun a => claimed X C a = true
  have hmemZ : ∀ a : Fin n, a ∈ Z ↔ claimed X C a = true := fun a => by simp [Z]
  have hXZ : attrs n X ⊆ Z := fun a ha =>
    (hmemZ a).mpr (claimed_eq_true.mpr (Or.inl (mem_attrs.mp ha)))
  have hclosed : ∀ g ∈ deps n F, g.lhs ⊆ Z → g.rhs ⊆ Z := by
    intro g hg hl
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    rcases keepsClaimClosed_eq_true.mp (hcl p hp) with ⟨l, hl', hlZ⟩ | hall
    · have hln : l < n := (hFn p hp).1 l hl'
      have := (hmemZ ⟨l, hln⟩).mp (hl (mem_attrs.mpr hl'))
      rw [hlZ] at this
      exact absurd this Bool.false_ne_true
    · intro a ha
      exact (hmemZ a).mpr (hall a (mem_attrs.mp ha))
  have hcloZ := attrClosure_subset_of_closed hXZ hclosed
  -- every pair of `C` names an attribute of the closure, by induction on its rank
  have hC : ∀ (a : Fin n) (k : ℕ), (∃ q ∈ C, q.1 = a ∧ q.2 = k) →
      ∃ g ∈ deps n F, a ∈ g.rhs ∧ ∀ b ∈ g.lhs, b ∈ attrs n X ∨
        ∃ k' < k, ∃ q ∈ C, q.1 = b ∧ q.2 = k' := by
    rintro a k ⟨q, hq, hqa, rfl⟩
    obtain ⟨p, hp, hq1, hlhs⟩ := rankedStep_eq_true.mp (hder q hq)
    refine ⟨_, mem_deps.mpr ⟨p, hp, rfl⟩, mem_attrs.mpr (hqa ▸ hq1), fun b hb => ?_⟩
    rcases hlhs b (mem_attrs.mp hb) with hbX | ⟨q', hq', hq'b, hlt⟩
    · exact Or.inl (mem_attrs.mpr hbX)
    · exact Or.inr ⟨q'.2, hlt, q', hq', hq'b, rfl⟩
  obtain ⟨p₀, hp₀, hq₀1, -⟩ := rankedStep_eq_true.mp (hder q₀ hq₀)
  have htn : q₀.1 < n := (hFn p₀ hp₀).2 _ hq₀1
  have htcl : (⟨q₀.1, htn⟩ : Fin n) ∈ attrClosure (deps n F) (attrs n X) :=
    mem_attrClosure_of_ranked hC ⟨q₀, hq₀, rfl, rfl⟩
  have hsn : s < n := hSn s hsS
  have hXS' : attrs n X ⊆ attrs n S := fun a ha => mem_attrs.mpr (hXS _ (mem_attrs.mp ha))
  intro hbcnf
  refine isBCNF_iff.mp hbcnf (attrs n X) (Finset.mem_powerset.mpr hXS') ⟨hXS', ?_, ?_⟩
  · intro hsub
    have h₁ := (hmemZ ⟨s, hsn⟩).mp (hcloZ (hsub (mem_attrs.mpr hsS)))
    rw [hsZ] at h₁
    exact Bool.false_ne_true h₁
  · intro hsub
    exact htX (mem_attrs.mp (hsub (Finset.mem_inter.mpr ⟨htcl, mem_attrs.mpr htS⟩)))

/-- **Completeness.** A well-formed instance `(n, F, S)` whose scheme violates BCNF has an
accepted certificate of encoded length at most `16 (L + 1)²`, where `L` is the length of the
canonical encoding of `(n, F, S)`. -/
private theorem check_complete {n : ℕ} {F : List (List ℕ × List ℕ)} {S : List ℕ}
    (hwf : WellFormed (n, F, S)) (hfeas : BoyceCoddNormalFormViolationFeasible (n, F, S)) :
    ∃ w : Certificate, check (n, F, S) w = true ∧
      (bitEncode w).length ≤ 16 * ((bitEncode (n, F, S)).length + 1) ^ 2 := by
  classical
  obtain ⟨hFn, hSn⟩ := hwf
  have hv : ∃ X' ∈ (attrs n S).powerset, IsBCNFViolation (deps n F) (attrs n S) X' := by
    by_contra hno
    exact hfeas (isBCNF_iff.mpr fun X' hX' hv => hno ⟨X', hX', hv⟩)
  obtain ⟨X', -, hXS', hnotS, hnotX⟩ := hv
  obtain ⟨s', hs'S, hs'K⟩ := Finset.not_subset.mp hnotS
  obtain ⟨t', ht'IS, ht'X⟩ := Finset.not_subset.mp hnotX
  obtain ⟨ht'K, ht'S⟩ := Finset.mem_inter.mp ht'IS
  set K := attrClosure (deps n F) X' with hK
  obtain ⟨r, hr_le, hr⟩ := exists_attrClosure_rank (deps n F) X'
  let rk : ℕ → ℕ := fun a => if h : a < n then r ⟨a, h⟩ else 0
  let Xl : List ℕ := S.filter fun a => decide (∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ X')
  let Cl : List (ℕ × ℕ) := ((F.flatMap Prod.snd).filter fun a =>
    decide (∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ K ∧ (⟨a, h⟩ : Fin n) ∉ X')).map fun a => (a, rk a)
  have hXl : ∀ a (h : a < n), a ∈ Xl ↔ (⟨a, h⟩ : Fin n) ∈ X' := by
    intro a h
    simp only [Xl, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h', ha⟩
      exact ha
    · intro ha
      exact ⟨mem_attrs.mp (hXS' ha), h, ha⟩
  have hCl : ∀ q ∈ Cl, ∃ h : q.1 < n,
      (⟨q.1, h⟩ : Fin n) ∈ K ∧ (⟨q.1, h⟩ : Fin n) ∉ X' ∧ q.2 = rk q.1 := by
    intro q hq
    simp only [Cl, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
    obtain ⟨a, ⟨-, h, haK, haX⟩, rfl⟩ := hq
    exact ⟨h, haK, haX, rfl⟩
  have hCl' : ∀ b : Fin n, b ∈ K → b ∉ X' → ((b : ℕ), r b) ∈ Cl := by
    intro b hbK hbX
    obtain ⟨g, hg, hbg, -⟩ := hr b hbK hbX
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    simp only [Cl, List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    refine ⟨b, ⟨⟨p, hp, mem_attrs.mp hbg⟩, b.isLt, hbK, hbX⟩, ?_⟩
    simp [rk, b.isLt]
  have hZ : ∀ a (h : a < n), claimed Xl Cl a = true ↔ (⟨a, h⟩ : Fin n) ∈ K := by
    intro a h
    rw [claimed_eq_true]
    constructor
    · rintro (ha | ⟨q, hq, rfl⟩)
      · exact subset_attrClosure _ _ ((hXl _ h).mp ha)
      · obtain ⟨h', hqK, -, -⟩ := hCl q hq
        exact hqK
    · intro haK
      by_cases haX : (⟨a, h⟩ : Fin n) ∈ X'
      · exact Or.inl ((hXl a h).mpr haX)
      · exact Or.inr ⟨_, hCl' _ haK haX, rfl⟩
  refine ⟨(Xl, Cl, (s' : ℕ), (t' : ℕ)), check_eq_true.mpr ⟨⟨hFn, hSn⟩, fun a ha =>
    (List.mem_filter.mp ha).1, mem_attrs.mp hs'S, mem_attrs.mp ht'S,
    Bool.eq_false_iff.mpr fun h => hs'K ((hZ _ s'.isLt).mp h),
    fun h => ht'X ((hXl _ t'.isLt).mp h), ⟨_, hCl' t' ht'K ht'X, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨hqn, hqK, hqX, hq2⟩ := hCl q hq
    obtain ⟨g, hg, hqg, hlhs⟩ := hr _ hqK hqX
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    refine rankedStep_eq_true.mpr ⟨p, hp, mem_attrs.mp hqg, fun l hl => ?_⟩
    have hln : l < n := (hFn p hp).1 l hl
    obtain ⟨hbK, hblt⟩ := hlhs ⟨l, hln⟩ (mem_attrs.mpr hl)
    by_cases hbX : (⟨l, hln⟩ : Fin n) ∈ X'
    · exact Or.inl ((hXl l hln).mpr hbX)
    · refine Or.inr ⟨_, hCl' _ hbK hbX, rfl, ?_⟩
      rw [hq2]
      simpa [rk, hqn] using hblt
  · intro p hp
    refine keepsClaimClosed_eq_true.mpr ?_
    by_cases hsub : attrs n p.1 ⊆ K
    · refine Or.inr fun r hr => ?_
      have hrn : r < n := (hFn p hp).2 r hr
      exact (hZ r hrn).mpr (rhs_subset_attrClosure (g := ⟨attrs n p.1, attrs n p.2⟩)
        (mem_deps.mpr ⟨p, hp, rfl⟩) hsub (mem_attrs.mpr hr))
    · obtain ⟨b, hb, hbK⟩ := Finset.not_subset.mp hsub
      exact Or.inl ⟨b, mem_attrs.mp hb, Bool.eq_false_iff.mpr fun h => hbK ((hZ _ b.isLt).mp h)⟩
  · have hX : (bitEncode Xl).length ≤ (bitEncode S).length :=
      length_bitEncode_sublist List.filter_sublist
    have hC : Cl.length ≤ (bitEncode F).length := by
      simp only [Cl, List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_flatMap]
      exact sum_le_of_decode (fun p : List ℕ × List ℕ => p.2.length)
        (fun _ _ hb => decoded_snd_list_length_le hb) (bitDecode_bitEncode F)
    have hCe := length_bitEncode_list_le (l := Cl) (m := 3 * n.size + 1) fun q hq => by
      obtain ⟨h, -, -, hq2⟩ := hCl q hq
      have hrank : q.2 ≤ n := by
        rw [hq2]
        simpa [rk, h] using hr_le ⟨q.1, h⟩
      have ha := Nat.size_le_size h.le
      have hb := Nat.size_le_size hrank
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    have hs := Nat.size_le_size s'.isLt.le
    have ht := Nat.size_le_size t'.isLt.le
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    set L := 2 * n.size + 1 + (2 * (bitEncode F).length + 1 + (bitEncode S).length)
    have h₁ : (bitEncode Cl).length ≤ L * (6 * L + 3) :=
      hCe.trans (Nat.mul_le_mul (by omega) (by omega))
    have h₂ : 2 * (bitEncode Xl).length + 2 * s'.val.size + t'.val.size ≤ 5 * L := by omega
    linarith only [h₁, h₂, Nat.zero_le L, Nat.zero_le (L ^ 2)]

/-! ### Membership in NP -/

/-- **BOYCE-CODD NORMAL FORM VIOLATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boyceCoddNormalFormViolation_mem_NP :
    boyceCoddNormalFormViolationDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hcp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hdp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BoyceCoddNormalFormViolationFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hc hc)) hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hd hd)) hd))
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list hcp) hcp))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list hdp) hdp))
    ?_ ?_ (fun _ _ => check_sound) (Polynomial.C 16 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := BoyceCoddNormalFormViolationInstance) x <;>
      simp [boyceCoddNormalFormViolationDec, hx]
  · unfold check rankedStep keepsClaimClosed claimed
    simp only [List.contains_eq_mem]
    fun_prop
  · rintro ⟨n, F, S⟩ ⟨hwf, hfeas⟩
    simpa using check_complete hwf hfeas

end MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation
