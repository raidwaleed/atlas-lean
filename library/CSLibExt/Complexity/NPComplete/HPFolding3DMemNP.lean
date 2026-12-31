/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Protein folding in the cubic HP model belongs to NP

A certificate is a list of lattice sites with natural-number coordinates. The verifier reads its
entries in residue order, and a missing entry as the origin. It checks that the residues are at
distinct sites and that consecutive residues are at adjacent sites, then counts the contacts and
compares the count with the threshold. A yes-instance has a list that passes, because translating a
folding changes neither its adjacencies nor its contacts and can make every coordinate a natural
number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D

open HPFolding StatMech.Lattice
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Point := ℕ × ℕ × ℕ

private def site (p : Point) : Site 3 := ![(p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)]

private def entry (w : List Point) (a : ℕ) : Point := w.getD a (0, 0, 0)

-- The site that a certificate gives to each of the first `n` residues.
private def sites (n : ℕ) (w : List Point) (a : Fin n) : Site 3 := site (entry w a)

private theorem site_inj {p q : Point} : site p = site q ↔ p = q := by
  simp [site, Prod.ext_iff, funext_iff, Fin.forall_fin_succ]

-- Truncated subtraction in both directions gives the distance between two natural numbers.
private def near (p q : Point) : Bool :=
  decide ((p.1 - q.1 + (q.1 - p.1)) + (p.2.1 - q.2.1 + (q.2.1 - p.2.1)) +
    (p.2.2 - q.2.2 + (q.2.2 - p.2.2)) = 1)

private theorem near_iff (p q : Point) :
    near p q = true ↔ (hypercubicLattice 3).Adj (site p) (site q) := by
  simp [near, hypercubicLattice_adj, Fin.sum_univ_succ, site]
  omega

private def hit (s : List Bool) (w : List Point) (a b : ℕ) : Bool :=
  decide (a + 1 < b) && s.getD a false && s.getD b false && near (entry w a) (entry w b)

private def check (z : HPFoldingInstance × List Point) : Bool :=
  let r := List.range z.1.1.length
  (r.all fun a => r.all fun b =>
    (!decide (entry z.2 a = entry z.2 b) || decide (a = b)) &&
      (!decide (b = a + 1) || near (entry z.2 a) (entry z.2 b))) &&
    decide (z.1.2 ≤ (r.flatMap fun a => r.filter (hit z.1.1 z.2 a)).length)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check hit near entry
  fun_prop

private theorem length_hits (s : List Bool) (w : List Point) :
    ((List.range s.length).flatMap fun a => (List.range s.length).filter (hit s w a)).length =
      (contacts 3 s (sites s.length w)).card := by
  classical
  have h (a b : Fin s.length) : hit s w a b = true ↔ a.1 + 1 < b.1 ∧ s.get a = true ∧
      s.get b = true ∧ (hypercubicLattice 3).Adj (sites s.length w a) (sites s.length w b) := by
    simp [hit, near_iff, sites, and_assoc]
  rw [List.length_flatMap]
  change ∑ a ∈ Finset.range s.length,
    ((Finset.range s.length).filter fun b => hit s w a b = true).card = _
  simp only [contacts, Finset.card_filter, Finset.sum_range, Fintype.sum_prod_type, h]

private theorem check_iff (i : HPFoldingInstance) (w : List Point) : check (i, w) = true ↔
    IsFolding 3 i.1 (sites i.1.length w) ∧
      i.2 ≤ (contacts 3 i.1 (sites i.1.length w)).card := by
  simp only [check, length_hits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    ← imp_iff_not_or, near_iff, IsFolding]
  refine and_congr_left fun _ => ⟨fun h => ⟨fun a b e => ?_, fun a b => ?_⟩, fun h a ha b hb => ?_⟩
  · exact Fin.ext ((h a a.2 b b.2).1 (site_inj.mp e))
  · exact (h a a.2 b b.2).2
  · exact ⟨fun e => congrArg Fin.val (@h.1 ⟨a, ha⟩ ⟨b, hb⟩ (congrArg site e)),
      h.2 ⟨a, ha⟩ ⟨b, hb⟩⟩

-- Consecutive sites are adjacent, so every coordinate moves by at most one per residue. Translating
-- the first site to `(n, n, n)` therefore puts all coordinates between `0` and `2 * n`.
private theorem complete {i : HPFoldingInstance} (h : HPFoldingFeasible 3 i) :
    ∃ w, check (i, w) = true ∧
      (bitEncode w).length ≤ i.1.length * (20 * i.1.length + 5) := by
  obtain ⟨f, hf, hk⟩ := h
  obtain ⟨o, ho⟩ : ∃ o : Site 3, ∀ a j, (f a j - o j).natAbs ≤ a.1 := by
    by_cases hs : 0 < i.1.length
    · refine ⟨f ⟨0, hs⟩, fun ⟨m, hm⟩ j => ?_⟩
      induction m with
      | zero => simp
      | succ m ih =>
        have hprev := ih (Nat.lt_of_succ_lt hm)
        have hstep := hf.2 ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ rfl
        rw [hypercubicLattice_adj] at hstep
        have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq hstep
        dsimp only at hprev ⊢
        omega
    · exact ⟨0, fun a => (hs a.pos).elim⟩
  let g (a : Fin i.1.length) (j : Fin 3) : ℕ := (f a j - o j + i.1.length).toNat
  let w : List Point := List.ofFn fun a => (g a 0, g a 1, g a 2)
  have hg (a j) : (g a j : ℤ) = f a j + (i.1.length - o j) := by
    have := ho a j
    simp only [g]
    omega
  have hw (a) : sites i.1.length w a = f a + fun j => i.1.length - o j := by
    funext j
    fin_cases j <;> simp [sites, entry, w, site, hg]
  refine ⟨w, (check_iff i w).mpr ?_, ?_⟩
  · have ha (a b) : (hypercubicLattice 3).Adj (sites i.1.length w a) (sites i.1.length w b) ↔
        (hypercubicLattice 3).Adj (f a) (f b) := by
      simp only [hypercubicLattice_adj, hw, Pi.add_apply, add_sub_add_right_eq_sub]
    have hc : contacts 3 i.1 (sites i.1.length w) = contacts 3 i.1 f := by
      ext p
      simp only [contacts, Finset.mem_filter, ha]
    exact ⟨⟨fun a b e => hf.1 (add_right_cancel ((hw a).symm.trans (e.trans (hw b)))),
      fun a b e => (ha a b).mpr (hf.2 a b e)⟩, hc ▸ hk⟩
  · refine (PolyRaw.length_encode_list_le w (10 * i.1.length + 2) fun p hp => ?_).trans ?_
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      have hd (j) : (g a j).size ≤ 2 * i.1.length := Nat.size_le.mpr <|
        lt_of_le_of_lt (by have := hg a j; have := ho a j; omega) Nat.lt_two_pow_self
      have := hd 0
      have := hd 1
      have := hd 2
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_left _ (by omega)

/-- **PROTEIN FOLDING IN THE 3D HP MODEL belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hpFolding3D_mem_NP :
    HPFolding.hpFoldingDec 3 ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := HPFoldingFeasible 3)
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat)
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) (fun x => ?_) polyRaw_check
    (fun i w h => ⟨_, (check_iff i w).mp h⟩)
    (Polynomial.X * (Polynomial.C 20 * Polynomial.X + Polynomial.C 5)) fun i h => ?_
  · unfold hpFoldingDec
    cases bitDecode (α := HPFoldingInstance) x <;> simp
  · obtain ⟨w, hc, hl⟩ := complete h
    have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    refine ⟨w, hc, hl.trans ?_⟩
    simpa using Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 20 hn) 5)

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D
