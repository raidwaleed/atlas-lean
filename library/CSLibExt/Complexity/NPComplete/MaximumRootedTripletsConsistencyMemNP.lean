/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumRootedTripletsConsistencyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAXIMUM ROOTED TRIPLETS CONSISTENCY belongs to NP

The species count is binary, so even listing all the leaves can take exponential space.
Instead, the certificate is a list of clusters, each given by a list of numbers. The verifier
checks on decoded values that the instance is well formed, that every cluster consists of species,
that any two clusters are nested or disjoint, and that at least `K` input triplets are displayed
by some cluster of the list. Completing the nonempty clusters by the root and singletons then
gives a hierarchy on the full leaf set. Conversely, for a hierarchy that displays at least `K`
input triplets, it suffices to keep one cluster per displayed triplet and restrict all of them to
the species occurring in the paired positions of these triplets.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Bioinformatics.Phylogenetics.Splits (isHierarchy_completion)

private def displays (c : List (List ℕ)) (t : ℕ × ℕ × ℕ) : Bool :=
  c.any fun C => decide (t.1 ∈ C) && decide (t.2.1 ∈ C) && !decide (t.2.2 ∈ C)

private def check (i : MaximumRootedTripletsConsistencyInstance) (c : List (List ℕ)) : Bool :=
  decide (0 < i.1) && i.2.1.all (fun t => decide (t.1 < t.2.1) && decide (t.2.1 < i.1) &&
    decide (t.2.2 < i.1) && !decide (t.2.2 = t.1) && !decide (t.2.2 = t.2.1)) &&
    decide (i.2.1.dedup = i.2.1) && c.all (fun C => C.all fun a => decide (a < i.1)) &&
    c.all (fun C => c.all fun D => C.all (fun a => decide (a ∈ D)) ||
      D.all (fun a => decide (a ∈ C)) || C.all fun a => !decide (a ∈ D)) &&
    decide (i.2.2 ≤ (i.2.1.filter (displays c)).length)

private theorem check_iff (i : MaximumRootedTripletsConsistencyInstance) (c : List (List ℕ)) :
    check i c = true ↔ WellFormed i ∧ (∀ C ∈ c, ∀ a ∈ C, a < i.1) ∧
      (∀ C ∈ c, ∀ D ∈ c, C.toFinset ⊆ D.toFinset ∨ D.toFinset ⊆ C.toFinset ∨
        Disjoint C.toFinset D.toFinset) ∧ i.2.2 ≤ (i.2.1.filter (displays c)).length := by
  simp [check, WellFormed, List.dedup_eq_self, Finset.subset_iff, Finset.disjoint_left, and_assoc,
    or_assoc]

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw
    (fun z : MaximumRootedTripletsConsistencyInstance × List (List ℕ) => check z.1 z.2) := by
  unfold check displays
  fun_prop

private theorem sound {i : MaximumRootedTripletsConsistencyInstance} {c : List (List ℕ)}
    (h : check i c = true) : WellFormed i ∧ MaximumRootedTripletsConsistencyFeasible i := by
  obtain ⟨hw, hb, hl, hk⟩ := (check_iff i c).mp h
  let F := (c.toFinset.image List.toFinset).filter Finset.Nonempty
  have mem (A : Finset ℕ) : A ∈ F ↔ (∃ C ∈ c, C.toFinset = A) ∧ A.Nonempty := by simp [F]
  refine ⟨hw, _, isHierarchy_completion (F := F) ⟨0, Finset.mem_range.mpr hw.1⟩ ?_ ?_,
    _, List.filter_sublist, hk, ?_⟩
  · intro A hA
    obtain ⟨⟨C, hC, rfl⟩, hne⟩ := (mem A).mp hA
    exact ⟨hne, fun a ha => Finset.mem_range.mpr (hb C hC a (List.mem_toFinset.mp ha))⟩
  · intro A hA B hB
    obtain ⟨C, hC, rfl⟩ := ((mem A).mp hA).1
    obtain ⟨D, hD, rfl⟩ := ((mem B).mp hB).1
    exact hl C hC D hD
  · intro t ht
    obtain ⟨C, hC, ⟨ha, hb⟩, hc⟩ : ∃ C ∈ c, (t.1 ∈ C ∧ t.2.1 ∈ C) ∧ t.2.2 ∉ C := by
      simpa [displays] using (List.mem_filter.mp ht).2
    have hCF := (mem C.toFinset).mpr ⟨⟨C, hC, rfl⟩, t.1, List.mem_toFinset.mpr ha⟩
    exact ⟨C.toFinset, Finset.mem_insert_of_mem (Finset.mem_union_left _ hCF),
      List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb, fun h => hc (List.mem_toFinset.mp h)⟩

private theorem complete {i : MaximumRootedTripletsConsistencyInstance} (hw : WellFormed i)
    (hf : MaximumRootedTripletsConsistencyFeasible i) :
    ∃ c, check i c = true ∧ c.length ≤ i.2.1.length ∧ ∀ C ∈ c, C.length ≤ 2 * i.2.1.length := by
  obtain ⟨H, hH, R, hR, hk, ht⟩ := hf
  choose! f hmem ha hb hc using ht
  let S := R.map Prod.fst ++ R.map (fun t => t.2.1)
  let g (t : ℕ × ℕ × ℕ) := S.filter fun a => decide (a ∈ f t)
  have hg (t : ℕ × ℕ × ℕ) (a : ℕ) : a ∈ g t ↔ a ∈ S ∧ a ∈ f t := by simp [g]
  refine ⟨R.map g, (check_iff i _).mpr ⟨hw, ?_, ?_, ?_⟩, by simpa using hR.length_le, ?_⟩
  · intro C hC a h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hC
    exact Finset.mem_range.mp ((hH.2.1 _ (hmem t ht)).2 ((hg t a).mp h).2)
  · intro C hC D hD
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hC
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hD
    simp only [Finset.subset_iff, Finset.disjoint_left, List.mem_toFinset, hg]
    rcases hH.2.2.2 _ (hmem t ht) _ (hmem u hu) with h | h | h
    · exact Or.inl fun _ hx => ⟨hx.1, h hx.2⟩
    · exact Or.inr (Or.inl fun _ hx => ⟨hx.1, h hx.2⟩)
    · exact Or.inr (Or.inr fun _ hx hy => Finset.disjoint_left.mp h hx.2 hy.2)
  · have hd : R.filter (displays (R.map g)) = R := List.filter_eq_self.mpr fun t h => by
      have h₁ : t.1 ∈ g t :=
        (hg _ _).mpr ⟨List.mem_append_left _ (List.mem_map_of_mem h), ha t h⟩
      have h₂ : t.2.1 ∈ g t :=
        (hg _ _).mpr ⟨List.mem_append_right _ (List.mem_map_of_mem h), hb t h⟩
      exact List.any_eq_true.mpr ⟨g t, List.mem_map_of_mem h, by
        simpa [h₁, h₂] using fun hx => hc t h ((hg _ _).mp hx).2⟩
    exact hk.trans ((congrArg List.length hd).ge.trans (hR.filter _).length_le)
  · intro C hC
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hC
    refine (List.length_filter_le _ S).trans ?_
    simpa [S, two_mul] using Nat.add_le_add hR.length_le hR.length_le

/-- **MAXIMUM ROOTED TRIPLETS CONSISTENCY belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumRootedTripletsConsistency_mem_NP :
    maximumRootedTripletsConsistencyDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MaximumRootedTripletsConsistencyFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat))) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat)) ?_ polyCheck
    (fun _ _ => sound) (Polynomial.X * (Polynomial.C 4 * Polynomial.X *
      (Polynomial.C 2 * Polynomial.X + 1) + 1)) ?_
  · intro x
    cases hx : bitDecode (α := MaximumRootedTripletsConsistencyInstance) x <;>
      simp [maximumRootedTripletsConsistencyDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hlen, hs⟩ := complete hw hf
    refine ⟨c, hc, ?_⟩
    have hT : i.2.1.length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list i.2.1).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hC : ∀ C ∈ c, (bitEncode C).length ≤
        2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := fun C hC =>
      (PolyRaw.length_encode_list_le C _ fun a ha => (PolyRaw.length_encode_nat_mono
        (((check_iff i c).mp hc).2.1 C hC a ha).le).trans (PolyRaw.length_encode_fst_le i)).trans
        (Nat.mul_le_mul_right _ ((hs C hC).trans (Nat.mul_le_mul_left 2 hT)))
    have h := (PolyRaw.length_encode_list_le c _ hC).trans
      (Nat.mul_le_mul_right _ (hlen.trans hT))
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    convert h using 2
    ring

end MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency
