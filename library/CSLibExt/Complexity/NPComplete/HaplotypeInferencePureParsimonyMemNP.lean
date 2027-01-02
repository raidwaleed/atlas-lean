/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimonyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP

An instance is a number `m` of sites, a list `G` of genotypes and a bound `K`. A certificate is a
list `H` of haplotypes, each written as a list of bits. The check `check i H` asks that `H` has at
most `K` entries, that each genotype has `m` sites and symbols at most `2`, and that two members
of `H` explain it: at each site their bits are both `0` at a `0`, both `1` at a `1`, and different
at a `2`. A bit missing from a member of `H` reads as `0`.

* `check_sound`: a passing certificate gives a well-formed, feasible instance. The members of `H`,
  read as functions on the `m` sites, form a set of at most `|H| ≤ K` haplotypes.
* `check_complete`: a well-formed, feasible instance has a passing certificate whose encoding is at
  most `7` times as long as that of the instance. The proof picks two explaining haplotypes for
  each genotype and lists the picked ones without repetition, so it lists nothing when `G` is
  empty, where `m` may be far larger than the encoding.
* `haplotypeInferencePureParsimony_mem_NP`: HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP,
  by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
* `genoRaw`, `genoRaw_eq`, `polyGenoRaw`: a test on raw bit strings that a genotype has a given
  number of sites and symbols at most `2`, its value on decoded genotypes, and its polynomial-time
  computability. The membership proof does not use them; verifiers on raw bit strings for related
  problems do.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The bits `a` and `b` of two haplotypes fit the genotype symbol `v` at one site: both are
`false` when `v = 0`, both are `true` when `v = 1`, and they differ when `v = 2`. -/
private def siteOk (v : ℕ) (a b : Bool) : Bool :=
  (!decide (v = 0) || !a && !b) && (!decide (v = 1) || a && b) &&
    (!decide (v = 2) || !decide (a = b))

/-- The check of a list `H` of haplotypes against a decoded instance `(m, G, K)`: `H` has at most
`K` entries, and each genotype has `m` sites, symbols at most `2`, and two members of `H` whose
bits fit its symbol at every site. A bit missing from a member of `H` reads as `false`. -/
private def check (i : HaplotypeInferencePureParsimonyInstance) (H : List (List Bool)) : Bool :=
  !decide (i.2.2 < H.length) && i.2.1.all fun g =>
    decide (g.length = i.1) && (g.all fun v => !decide (2 < v)) &&
      H.any fun h₁ => H.any fun h₂ => (List.range g.length).all fun k =>
        siteOk (g.getD k 0) (h₁.getD k false) (h₂.getD k false)

private theorem siteOk_iff {v : ℕ} {a b : Bool} :
    siteOk v a b = true ↔
      (v = 0 → a = false ∧ b = false) ∧ (v = 1 → a = true ∧ b = true) ∧ (v = 2 → a ≠ b) := by
  cases a <;> cases b <;> simp [siteOk]

private theorem check_iff {i : HaplotypeInferencePureParsimonyInstance} {H : List (List Bool)} :
    check i H = true ↔ H.length ≤ i.2.2 ∧ ∀ g ∈ i.2.1, (g.length = i.1 ∧ ∀ v ∈ g, v ≤ 2) ∧
      ∃ h₁ ∈ H, ∃ h₂ ∈ H, ∀ k < g.length,
        (g.getD k 0 = 0 → h₁.getD k false = false ∧ h₂.getD k false = false) ∧
        (g.getD k 0 = 1 → h₁.getD k false = true ∧ h₂.getD k false = true) ∧
        (g.getD k 0 = 2 → h₁.getD k false ≠ h₂.getD k false) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.mem_range, siteOk_iff]

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance: the haplotypes
it lists explain every genotype, and there are at most `K` of them. -/
private theorem check_sound {i : HaplotypeInferencePureParsimonyInstance} {H : List (List Bool)}
    (h : check i H = true) : WellFormed i ∧ HaplotypeInferencePureParsimonyFeasible i := by
  obtain ⟨hK, hG⟩ := check_iff.mp h
  -- the haplotype that a list of bits spells: the bit at position `k` at site `k`
  let toHap : List Bool → Fin i.1 → Bool := fun l k => l.getD k false
  refine ⟨fun g hg => (hG g hg).1, (H.map toHap).toFinset,
    (List.toFinset_card_le _).trans (by simpa using hK), fun g hg => ?_⟩
  obtain ⟨⟨hm, -⟩, h₁, h₁H, h₂, h₂H, he⟩ := hG g hg
  exact ⟨toHap h₁, List.mem_toFinset.mpr (List.mem_map_of_mem h₁H), toHap h₂,
    List.mem_toFinset.mpr (List.mem_map_of_mem h₂H), fun k => he k (k.2.trans_eq hm.symm)⟩

/-! ### Short certificates -/

/-- If each entry of `L` encodes in `n` bits, framing the entries takes `2 * n + 1` bits per
entry, including the delimiter. -/
theorem length_bitEncode_list_of_eq {α : Type} [BitstringEncoding α] (L : List α)
    (n : ℕ) (h : ∀ a ∈ L, (bitEncode a).length = n) :
    (bitEncode L).length = L.length * (2 * n + 1) := by
  change (((L.map bitEncode).map delimit).flatten).length = _
  rw [List.length_flatten, List.map_map, List.map_map,
    List.map_congr_left (g := fun _ => 2 * n + 1) fun a ha => by simp [h a ha]]
  simp [Nat.mul_comm]

/-- **Completeness.** A well-formed instance with a set of at most `K` haplotypes that explains
every genotype has a passing certificate whose encoding is at most `7` times as long as that of the
instance. -/
private theorem check_complete {i : HaplotypeInferencePureParsimonyInstance} (hw : WellFormed i)
    (hf : HaplotypeInferencePureParsimonyFeasible i) :
    ∃ H, check i H = true ∧ (bitEncode H).length ≤ 7 * (bitEncode i).length := by
  classical
  obtain ⟨m, G, K⟩ := i
  obtain ⟨S, hK, hS⟩ := hf
  choose! a ha b hb hab using hS
  -- the haplotypes `a g` and `b g` picked for the genotypes `g`
  let T : Finset (Fin m → Bool) := G.toFinset.biUnion fun g => {a g, b g}
  have hTS : T ⊆ S := by
    simpa [T, Finset.biUnion_subset, Finset.insert_subset_iff] using fun g hg => ⟨ha g hg, hb g hg⟩
  have hT {g} (hg : g ∈ G) {h} (hh : h = a g ∨ h = b g) : List.ofFn h ∈ T.toList.map List.ofFn :=
    List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_biUnion.mpr
      ⟨g, List.mem_toFinset.mpr hg, by simpa using hh⟩))
  refine ⟨T.toList.map List.ofFn, check_iff.mpr ⟨?_, fun g hg => ⟨hw g hg, _, hT hg (.inl rfl), _,
    hT hg (.inr rfl), fun k hk => ?_⟩⟩, ?_⟩
  · simpa using (Finset.card_le_card hTS).trans hK
  · have hkm : k < m := hk.trans_eq (hw g hg).1
    simpa [List.getD_eq_getElem, hkm] using hab g hg ⟨k, hkm⟩
  -- at most two haplotypes per genotype, and the genotypes spend at least `|G| m` bits
  have hcard : T.card ≤ G.length * 2 := (Finset.card_biUnion_le_card_mul _ _ 2 fun _ _ =>
    Finset.card_le_two).trans (Nat.mul_le_mul_right 2 (List.toFinset_card_le G))
  have hsum := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le)
    (bitDecode_bitEncode G)
  rw [List.map_congr_left (g := fun _ => m) fun g hg => (hw g hg).1] at hsum
  have hlen := PolyRaw.length_le_encode_list G
  rw [length_bitEncode_list_of_eq _ (3 * m) (by simp [length_bitEncode_bits]), List.length_map,
    Finset.length_toList]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, PolyRaw.encode_prod,
    List.length_append, length_delimit] at hsum ⊢
  nlinarith [Nat.mul_le_mul_right m hcard]

/-! ### A raw test of one genotype -/

/-- Test whether `g` consists of `decodeNat m` complete frames, each encoding a number at
most `2`. The input to the frame loop's predicate is `delimit m ++ g`. -/
def genoRaw (m g : List Bool) : Bool :=
  frameCountEq m g && allF (fun c v => !decide (decodeNat c < decodeNat v)) [false, true] g

/-- When `gr` decodes as `g`, `genoRaw mr gr` checks the length against the number encoded
by `mr` and checks that every entry is at most `2`. -/
theorem genoRaw_eq (mr : List Bool) {gr : List Bool} {g : List ℕ}
    (hg : bitDecode gr = some g) :
    genoRaw mr gr = (decide (g.length = decodeNat mr) && g.all fun v => !decide (2 < v)) := by
  rw [genoRaw, frameCountEq_decode hg, allF_decode hg (Q := fun v => !decide (2 < v))
    fun vr v hv => by rw [(Option.some.inj hv : decodeNat vr = v)]; rfl]

/-- Checking the number of sites and the alphabet of a genotype, with the site count in
the first frame and the genotype in the suffix, takes polynomial time. -/
theorem polyGenoRaw : IsPolyTime fun s => genoRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame)
    (polyAllF (P := fun c v => !decide (decodeNat c < decodeNat v))
      (polyNotB (polyNatLt polyFirstFrame polyAfterFrame)) (polyConst [false, true]) polyAfterFrame)

/-! ### Membership in NP -/

private theorem polyCheck : PolyRaw fun z : HaplotypeInferencePureParsimonyInstance ×
    List (List Bool) => check z.1 z.2 := by
  simp only [check, siteOk]
  fun_prop

/-- **HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem haplotypeInferencePureParsimony_mem_NP :
    haplotypeInferencePureParsimonyDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn))
    (polyCanonical_list (polyCanonical_list polyCanonical_bool))
    (polyDecodable_list (polyDecodable_list polyDecodable_bool))
    (P := fun i => WellFormed i ∧ HaplotypeInferencePureParsimonyFeasible i) (fun x => ?_)
    polyCheck (fun _ _ => check_sound) (7 * Polynomial.X) fun i h => ?_
  · cases hx : bitDecode (α := HaplotypeInferencePureParsimonyInstance) x <;>
      simp [haplotypeInferencePureParsimonyDec, hx]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony
