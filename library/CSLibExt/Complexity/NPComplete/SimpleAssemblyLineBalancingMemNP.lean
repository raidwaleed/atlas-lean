/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SIMPLE ASSEMBLY LINE BALANCING (SALBP-1) belongs to NP

`simpleAssemblyLineBalancing_mem_NP` states that `simpleAssemblyLineBalancingDec` belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate and what the verifier checks -/

-- The certificate gives every task a station, a rank that grows along every arc, and a row of
-- times that bounds the load of its station: the station and the rank of every task, a list of
-- the task indices, and for every task `j` a row of times that covers the tasks at the station
-- of `j`.
private abbrev Cert := List ℕ × List ℕ × List ℕ × List (List ℕ)

private abbrev Input := SimpleAssemblyLineBalancingInstance × Cert

-- What the verifier checks: every arc joins two tasks, raises the rank and keeps the station
-- order; the listed indices cover the tasks; every station is below `K`; and the row of every
-- task `j` sums to at most `c` and is at least the time of every task at the station of `j`.
private abbrev Accepts (z : Input) : Prop :=
  (∀ e ∈ z.1.2.1, e.1 < z.1.1.length ∧ e.2 < z.1.1.length ∧
    z.2.2.1.getD e.1 0 < z.2.2.1.getD e.2 0 ∧ z.2.1.getD e.1 0 ≤ z.2.1.getD e.2 0) ∧
  (∀ l ∈ z.2.2.2.1, l < z.1.1.length ∧ z.2.1.getD l 0 < z.1.2.2.2) ∧
  (0 < z.1.1.length → 0 ∈ z.2.2.2.1) ∧
  (∀ l ∈ z.2.2.2.1, l + 1 < z.1.1.length → l + 1 ∈ z.2.2.2.1) ∧
  ∀ j ∈ z.2.2.2.1, (z.2.2.2.2.getD j []).sum ≤ z.1.2.2.1 ∧
    ∀ l ∈ z.2.2.2.1, z.2.1.getD l 0 = z.2.1.getD j 0 →
      z.1.1.getD l 0 ≤ (z.2.2.2.2.getD j []).getD l 0

private def check (z : Input) : Bool := decide (Accepts z)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check Accepts
  simp only [List.decide_forall_mem, Bool.decide_and, decide_implies, dite_eq_ite]
  fun_prop

/-! ### Soundness -/

-- A prefix of a row sums to at most the whole row.
private theorem sum_fin_getD_le (r : List ℕ) (n : ℕ) : ∑ l : Fin n, r.getD l 0 ≤ r.sum := by
  rw [Fin.sum_univ_eq_sum_range (fun l => r.getD l 0)]
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    cases r with
    | nil => simp
    | cons a t =>
      rw [Finset.sum_range_succ']
      simpa [add_comm] using ih t

private theorem sound {i : SimpleAssemblyLineBalancingInstance} {c : Cert} (h : Accepts (i, c)) :
    WellFormed i ∧ SimpleAssemblyLineBalancingFeasible i := by
  obtain ⟨harc, hst, h0, hs, hrow⟩ := h
  -- The listed indices contain `0` and are closed under successors below `n`.
  have hmem : ∀ l : Fin i.1.length, (l : ℕ) ∈ c.2.2.1 := fun ⟨l, hl⟩ => by
    induction l with
    | zero => exact h0 hl
    | succ l ih => exact hs l (ih (Nat.lt_of_succ_lt hl)) hl
  refine ⟨⟨fun e he => ⟨(harc e he).1, (harc e he).2.1⟩, fun v hv => ?_⟩, ?_⟩
  · -- Ranks grow along every chain of arcs, so no task precedes itself.
    have key : ∀ a b, Relation.TransGen (fun a b => (a, b) ∈ i.2.1) a b →
        c.2.1.getD a 0 < c.2.1.getD b 0 := by
      intro a b hab
      induction hab with
      | single h => exact (harc _ h).2.2.1
      | tail _ h ih => exact ih.trans (harc _ h).2.2.1
    exact lt_irrefl _ (key v v hv)
  · let f : Fin i.1.length → Fin i.2.2.2 := fun l => ⟨c.1.getD l 0, (hst _ (hmem l)).2⟩
    refine ⟨f, fun a b hab => Fin.mk_le_mk.mpr (harc _ hab).2.2.2, fun k => ?_⟩
    by_cases hk : ∃ j, f j = k
    · obtain ⟨j, rfl⟩ := hk
      obtain ⟨hsum, hle⟩ := hrow j (hmem j)
      calc ∑ l ∈ Finset.univ.filter (fun l => f l = f j), i.1.get l
          ≤ ∑ l ∈ Finset.univ.filter (fun l => f l = f j), (c.2.2.2.getD j []).getD l 0 := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hf : c.1.getD l 0 = c.1.getD j 0 :=
              congrArg Fin.val (Finset.mem_filter.mp hl).2
            have := hle l (hmem l) hf
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l.2] using this
        _ ≤ ∑ l : Fin i.1.length, (c.2.2.2.getD j []).getD l 0 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ (c.2.2.2.getD j []).sum := sum_fin_getD_le _ _
        _ ≤ i.2.2.1 := hsum
    · rw [Finset.filter_false_of_mem fun j _ hj => hk ⟨j, hj⟩, Finset.sum_empty]
      exact Nat.zero_le _

/-! ### Completeness -/

-- Entrywise smaller naturals take no more bits.
private theorem length_bitEncode_le_of_forall₂ {as bs : List ℕ} (h : List.Forall₂ (· ≤ ·) as bs) :
    (bitEncode as).length ≤ (bitEncode bs).length := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih =>
    simp only [PolyRaw.encode_cons, List.length_append, length_delimit]
    have := PolyRaw.length_encode_nat_mono hab
    omega

-- For the witness constructed below, each of the four lists has at most `N` entries,
-- each encoded in at most `N` bits, where `N` is the encoded length of the instance.
private noncomputable def certPoly : Polynomial ℕ :=
  7 * (Polynomial.X * (2 * Polynomial.X + 1)) + 3

private theorem complete {i : SimpleAssemblyLineBalancingInstance} (hwf : WellFormed i)
    (hf : SimpleAssemblyLineBalancingFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧
      (bitEncode c).length ≤ certPoly.eval (bitEncode i).length := by
  classical
  obtain ⟨f, hfa, hfs⟩ := hf
  -- The rank of a task: the number of tasks that precede it.
  let R : ℕ → ℕ → Prop := fun a b => (a, b) ∈ i.2.1
  let rk : Fin i.1.length → ℕ := fun v =>
    (Finset.univ.filter fun u : Fin i.1.length => Relation.TransGen R u v).card
  have hrk : ∀ v, rk v < i.1.length := fun v =>
    calc rk v < (Finset.univ : Finset (Fin i.1.length)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ _, hwf.2 v⟩)
      _ = i.1.length := Finset.card_fin _
  have hmono : ∀ a b : Fin i.1.length, R a b → rk a < rk b := fun a b hab => by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).mpr
      ⟨a, ?_, ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2.tail hab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single hab⟩
    · exact fun h => hwf.2 a (Finset.mem_filter.mp h).2
  -- The row of task `j`: the times of the tasks at its station, and zero for the others.
  let row : Fin i.1.length → List ℕ := fun j =>
    List.ofFn fun l : Fin i.1.length => if f l = f j then i.1.get l else 0
  let c : Cert := (List.ofFn fun l => (f l : ℕ), List.ofFn rk, List.range i.1.length,
    List.ofFn row)
  have hst : ∀ l (hl : l < i.1.length), c.1.getD l 0 = f ⟨l, hl⟩ := fun l hl => by
    simp [c, List.getD_eq_getElem?_getD, hl]
  have hrank : ∀ l (hl : l < i.1.length), c.2.1.getD l 0 = rk ⟨l, hl⟩ := fun l hl => by
    simp [c, List.getD_eq_getElem?_getD, hl]
  have hrow : ∀ j (hj : j < i.1.length), c.2.2.2.getD j [] = row ⟨j, hj⟩ := fun j hj => by
    simp [c, List.getD_eq_getElem?_getD, hj]
  refine ⟨c, decide_eq_true ⟨fun e he => ?_, fun l hl => ?_, fun h => List.mem_range.mpr h,
    fun l _ h => List.mem_range.mpr h, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hwf.1 e he
    refine ⟨h₁, h₂, ?_, ?_⟩
    · rw [hrank _ h₁, hrank _ h₂]
      exact hmono ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ he
    · rw [hst _ h₁, hst _ h₂]
      exact hfa ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ he
  · have hl' : l < i.1.length := List.mem_range.mp hl
    exact ⟨hl', by rw [hst _ hl']; exact (f _).2⟩
  · have hj' : j < i.1.length := List.mem_range.mp hj
    rw [hrow _ hj']
    refine ⟨?_, fun l hl hfl => ?_⟩
    · rw [List.sum_ofFn, ← Finset.sum_filter]
      exact hfs (f ⟨j, hj'⟩)
    · have hl' : l < i.1.length := List.mem_range.mp hl
      rw [hst _ hl', hst _ hj'] at hfl
      have hfl' : f ⟨l, hl'⟩ = f ⟨j, hj'⟩ := Fin.ext hfl
      simp [row, List.getD_eq_getElem?_getD, hl', hfl']
  · set N := (bitEncode i).length
    have ht := PolyRaw.length_encode_fst_le i
    have hn : i.1.length ≤ N := (PolyRaw.length_le_encode_list _).trans ht
    have hK : (bitEncode i.2.2.2).length ≤ N := (PolyRaw.length_encode_snd_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have h₁ : (bitEncode c.1).length ≤ N * (2 * N + 1) := by
      refine (PolyRaw.length_encode_list_le _ N fun a ha => ?_).trans
        (Nat.mul_le_mul_right _ (by simpa [c] using hn))
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
      exact (PolyRaw.length_encode_nat_mono (f l).2.le).trans hK
    have h₂ : (bitEncode c.2.1).length ≤ N * (2 * N + 1) := by
      refine bounded_nat_list_encode_length_le _ N (by simpa [c] using hn) fun a ha => ?_
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
      exact (hrk l).trans_le hn
    have h₃ : (bitEncode c.2.2.1).length ≤ N * (2 * N + 1) :=
      bounded_nat_list_encode_length_le _ N (by simpa [c] using hn)
        fun a ha => (List.mem_range.mp ha).trans_le hn
    have h₄ : (bitEncode c.2.2.2).length ≤ N * (2 * N + 1) := by
      refine (PolyRaw.length_encode_list_le _ N fun r hr => ?_).trans
        (Nat.mul_le_mul_right _ (by simpa [c] using hn))
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      refine (length_bitEncode_le_of_forall₂ (bs := i.1) ?_).trans ht
      rw [List.forall₂_iff_get]
      refine ⟨by simp [row], fun k h₁ h₂ => ?_⟩
      simp only [row, List.get_ofFn]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    simp only [PolyRaw.length_encode_prod, certPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    omega

/-! ### Membership in NP -/

/-- **SIMPLE ASSEMBLY LINE BALANCING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem simpleAssemblyLineBalancing_mem_NP :
    simpleAssemblyLineBalancingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SimpleAssemblyLineBalancingFeasible i)
    (polyCanonical_prod cl (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
      (polyCanonical_prod cn cn)))
    (polyDecodable_prod dl (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
      (polyDecodable_prod dn dn)))
    (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_list cl))))
    (polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_list dl))))
    (fun x => ?_) polyCheck (fun i c h => sound (of_decide_eq_true h)) certPoly
    (fun i h => complete h.1 h.2)
  cases hx : bitDecode (α := SimpleAssemblyLineBalancingInstance) x <;>
    simp [simpleAssemblyLineBalancingDec, hx]

end MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing
