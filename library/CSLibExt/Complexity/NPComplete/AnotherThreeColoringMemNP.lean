/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.AnotherThreeColoringDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD

/-!
# ANOTHER 3-COLORING belongs to NP

The certificate replaces the given color list. Check well-formedness with each list, then
try all six permutations as three-entry lookup tables. A simultaneous scan compares the
lists at every vertex, so even a change confined to isolated vertices is detected.

The typed verifier loops over the supplied lists, never up to the binary vertex count.
For a yes-instance the given list already has one entry per vertex, and each entry of the
replacement list constructed from a second coloring costs at most five bits including its frame.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := AnotherThreeColoringInstance × List ℕ

/-! ### Checking a single coloring -/

private theorem given_val {i : AnotherThreeColoringInstance} (hl : i.2.2.length = i.1)
    (hb : ∀ a ∈ i.2.2, a < 3) (v : Fin i.1) : (given i v).val = i.2.2.getD v 0 := by
  rw [given, Fin.val_ofNat, List.getD_eq_getElem _ _ (hl.symm ▸ v.isLt)]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem _))

-- With valid endpoints it is enough to check color inequality on the listed orientations.
private theorem wellFormed_iff (i : AnotherThreeColoringInstance) :
    WellFormed i ↔ (i.2.1.Nodup ∧ ∀ e ∈ i.2.1,
      e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
      i.2.2.length = i.1 ∧ (∀ a ∈ i.2.2, a < 3) ∧
      ∀ e ∈ i.2.1, i.2.2.getD e.1 0 ≠ i.2.2.getD e.2 0 := by
  unfold WellFormed
  refine and_congr_right fun hg => and_congr_right fun hl => and_congr_right fun hb => ?_
  constructor
  · intro hp e he
    obtain ⟨hu, hv, hne, -⟩ := hg.2 e he
    have h := hp ⟨e.1, hu⟩ ⟨e.2, hv⟩ ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rwa [Ne, Fin.ext_iff, given_val hl hb, given_val hl hb] at h
  · intro hp u v huv
    rw [Ne, Fin.ext_iff, given_val hl hb, given_val hl hb]
    rcases huv.2 with h | h
    · exact hp _ h
    · exact (hp _ h).symm

/-! ### Comparing the two color lists -/

private def table (σ : Equiv.Perm (Fin 3)) : List ℕ := List.ofFn fun a => (σ a).val

private def Renames (c d t : List ℕ) : Prop :=
  List.Forall₂ (fun a b => b = t.getD a 0) c d

private theorem renames_iff {i : AnotherThreeColoringInstance} {d : List ℕ}
    (hc : WellFormed i) (hd : WellFormed (i.1, i.2.1, d)) (σ : Equiv.Perm (Fin 3)) :
    Renames i.2.2 d (table σ) ↔ ∀ v, given (i.1, i.2.1, d) v = σ (given i v) := by
  have hl : d.length = i.1 := hd.2.1
  have atVertex (v : Fin i.1) : given (i.1, i.2.1, d) v = σ (given i v) ↔
      d.getD v 0 = (table σ).getD (i.2.2.getD v 0) 0 := by
    rw [Fin.ext_iff, given_val hd.2.1 hd.2.2.1, ← given_val hc.2.1 hc.2.2.1]
    have ht : (given i v).val < (table σ).length := by
      rw [table, List.length_ofFn]
      exact (given i v).isLt
    rw [List.getD_eq_getElem _ _ ht]
    simp only [table, List.getElem_ofFn, Fin.eta]
  rw [Renames, List.forall₂_iff_get]
  constructor
  · intro h v
    have h₁ : v.val < i.2.2.length := hc.2.1.symm ▸ v.isLt
    have h₂ : v.val < d.length := hl.symm ▸ v.isLt
    rw [atVertex, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
    exact h.2 v h₁ h₂
  · intro h
    refine ⟨hc.2.1.trans hl.symm, fun k hk hk' => ?_⟩
    let v : Fin i.1 := ⟨k, hl ▸ hk'⟩
    have hv := (atVertex v).mp (h v)
    simpa only [v, List.get_eq_getElem, List.getD_eq_getElem _ _ hk,
      List.getD_eq_getElem _ _ hk'] using hv

private def Check (i : AnotherThreeColoringInstance) (d : List ℕ) : Prop :=
  WellFormed i ∧ WellFormed (i.1, i.2.1, d) ∧ ¬ ∃ σ, Renames i.2.2 d (table σ)

attribute [local fun_prop] PolyRaw.zip

open Classical in
private theorem polyCheck : PolyRaw fun p : Input => decide (Check p.1 p.2) := by
  have ren (c d : List ℕ) : (∃ σ, Renames c d (table σ)) ↔
      ∃ t ∈ Finset.univ.toList.map table, c.length = d.length ∧
        ∀ p ∈ c.zip d, p.2 = t.getD p.1 0 := by
    simp [List.mem_map, Renames, List.forall₂_iff_zip, Prod.forall]
  simp only [Check, wellFormed_iff, ren, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

private theorem sound {i : AnotherThreeColoringInstance} {d : List ℕ} (h : Check i d) :
    WellFormed i ∧ AnotherThreeColoringFeasible i := by
  obtain ⟨hc, hd, hne⟩ := h
  refine ⟨hc, SimpleGraph.Coloring.mk (given (i.1, i.2.1, d)) (fun {u v} => hd.2.2.2 u v), ?_⟩
  rintro ⟨σ, hσ⟩
  exact hne ⟨σ, (renames_iff hc hd σ).mpr hσ⟩

private theorem complete {i : AnotherThreeColoringInstance}
    (hc : WellFormed i) (hf : AnotherThreeColoringFeasible i) :
    ∃ d, Check i d ∧ (bitEncode d).length ≤ (bitEncode i).length * 5 := by
  obtain ⟨f, hne⟩ := hf
  let d := List.ofFn fun v => (f v).val
  have hl : d.length = i.1 := List.length_ofFn
  have hb : ∀ a ∈ d, a < 3 := by
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    exact (f v).isLt
  have eq (v : Fin i.1) : given (i.1, i.2.1, d) v = f v := by
    change Fin.ofNat 3 (d.getD v 0) = f v
    rw [List.getD_eq_getElem d 0 (hl.symm ▸ v.isLt)]
    simp only [d, List.getElem_ofFn, Fin.eta, Fin.ofNat_val_eq_self]
  have hd : WellFormed (i.1, i.2.1, d) := by
    refine ⟨hc.1, hl, hb, fun u v huv => ?_⟩
    rw [eq, eq]
    exact f.valid huv
  refine ⟨d, ⟨hc, hd, ?_⟩, ?_⟩
  · rintro ⟨σ, hσ⟩
    exact hne ⟨σ, fun v => (eq v).symm.trans ((renames_iff hc hd σ).mp hσ v)⟩
  · have hsize := list_nat_encode_length_le d 2 fun a ha =>
      Nat.size_le.mpr (lt_trans (hb a ha) (by decide))
    refine hsize.trans (Nat.mul_le_mul_right 5 ?_)
    rw [hl, ← hc.2.1]
    simp only [PolyRaw.encode_prod, List.length_append]
    exact (PolyRaw.length_le_encode_list _).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

/-- **ANOTHER 3-COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem anotherThreeColoring_mem_NP :
    anotherThreeColoringDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cc := polyCanonical_list cn
  have dc := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ AnotherThreeColoringFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cc))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dc))
    cc dc ?_ polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * Polynomial.C 5) ?_
  · intro x
    cases hx : bitDecode (α := AnotherThreeColoringInstance) x <;>
      simp [anotherThreeColoringDec, hx]
  · rintro i ⟨hc, hf⟩
    simpa only [decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      using complete hc hf

end MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring
