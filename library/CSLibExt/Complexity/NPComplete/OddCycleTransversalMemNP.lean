/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OddCycleTransversalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ODD CYCLE TRANSVERSAL belongs to NP

For a decoded instance `(n, E, K)`, the verifier checks well-formedness and reads two lists:
`S` gives the vertices to remove and membership in `T` gives the two colors. The check `octOk`
requires at most `K` entries in `S` and, for each edge, an endpoint in `S` or exactly one
endpoint in `T`.

For a well-formed feasible instance, `octOk_complete` constructs both lists using only edge
endpoints. Each list has at most `2 |E|` entries, all below `n`, so this witness has polynomial
encoded length even when the graph has many isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The check of a pair `(S, T)` of lists of naturals against a decoded instance `(n, E, K)`: `S`
has at most `K` entries, and every edge of `E` has an endpoint in `S` or exactly one endpoint in
`T`. -/
private def octOk (i : OddCycleTransversalInstance) (S T : List ℕ) : Bool :=
  decide (S.length ≤ i.2.2) && i.2.1.all fun e =>
    decide (e.1 ∈ S) || decide (e.2 ∈ S) || (decide (e.1 ∈ T) != decide (e.2 ∈ T))

/-- **Soundness.** A passing pair `(S, T)` gives the vertices listed in `S`, at most `K` of them,
and the two-coloring of the remaining vertices by membership in `T`. -/
private theorem octOk_sound {i : OddCycleTransversalInstance} {S T : List ℕ}
    (h : octOk i S T = true) : OddCycleTransversalFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [octOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, decide_eq_decide] at h
  obtain ⟨hS, hE⟩ := h
  let D : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ S
  have hD : D.card ≤ K := by
    calc D.card = (D.map Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ S.toFinset.card := Finset.card_le_card fun a ha => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      _ ≤ S.length := List.toFinset_card_le S
      _ ≤ K := hS
  refine ⟨D, hD, ⟨SimpleGraph.Coloring.mk
    (fun v => if ((v : Fin n) : ℕ) ∈ T then 1 else 0) fun {u v} huv => ?_⟩⟩
  have hu : ((u : Fin n) : ℕ) ∉ S := by simpa [D] using u.2
  have hv : ((v : Fin n) : ℕ) ∉ S := by simpa [D] using v.2
  change (u : Fin n) ≠ v ∧ ((((u : Fin n) : ℕ), ((v : Fin n) : ℕ)) ∈ E ∨
    (((v : Fin n) : ℕ), ((u : Fin n) : ℕ)) ∈ E) at huv
  have hT : ¬ ((((u : Fin n) : ℕ) ∈ T) ↔ (((v : Fin n) : ℕ) ∈ T)) := by
    rcases huv.2 with he | he
    · have := hE _ he
      simp only at this
      tauto
    · have := hE _ he
      simp only at this
      tauto
  by_cases h₁ : ((u : Fin n) : ℕ) ∈ T <;> by_cases h₂ : ((v : Fin n) : ℕ) ∈ T <;> simp_all

/-- **Completeness.** A well-formed feasible instance passes the pair of the endpoints in a set
of at most `K` removed vertices and the endpoints on one side of a two-coloring of the remaining
graph; both lists have at most `2 |E|` entries, each below `n`. -/
private theorem octOk_complete {i : OddCycleTransversalInstance} (hw : WellFormed i)
    (hf : OddCycleTransversalFeasible i) :
    ∃ S T : List ℕ, octOk i S T = true ∧ S.length ≤ 2 * i.2.1.length ∧
      T.length ≤ 2 * i.2.1.length ∧ (∀ v ∈ S, v < i.1) ∧ ∀ v ∈ T, v < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨D, hD, ⟨c⟩⟩ := hf
  obtain ⟨-, hE⟩ := hw
  let ends : List ℕ := E.flatMap fun e => [e.1, e.2]
  have hends : ∀ v ∈ ends, v < n := by
    intro v hv
    simp only [ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨e, he, rfl | rfl⟩ := hv
    · exact (hE e he).1
    · exact (hE e he).2.1
  have hlen : ends.length = 2 * E.length := by
    simp [ends, List.length_flatMap, Nat.mul_comm]
  -- The side of a vertex in the two-coloring `c` of the vertices outside `D`, and `0` elsewhere.
  let col : ℕ → Fin 2 := fun v =>
    if h : v < n then
      if h' : (⟨v, h⟩ : Fin n) ∈ D then 0 else c ⟨⟨v, h⟩, by simpa using h'⟩
    else 0
  let S : List ℕ := (D.toList.map Fin.val).filter (· ∈ ends)
  let T : List ℕ := ends.filter fun v => col v = 1
  have hSn : ∀ v ∈ S, v < n := by
    intro v hv
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    exact d.isLt
  have hSe : S ⊆ ends := fun v hv => by simpa using (List.mem_filter.mp hv).2
  have hSnd : S.Nodup :=
    (List.Nodup.map Fin.val_injective (Finset.nodup_toList D)).filter _
  refine ⟨S, T, ?_, hlen ▸ (List.subperm_of_subset hSnd hSe).length_le,
    hlen ▸ List.length_filter_le _ _, hSn,
    fun v hv => hends v (List.mem_filter.mp hv).1⟩
  simp only [octOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, decide_eq_decide]
  refine ⟨(List.length_filter_le _ _).trans (by simpa using hD), fun e he => ?_⟩
  obtain ⟨h₁, h₂, hne, -⟩ := hE e he
  have he₁ : e.1 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
  have he₂ : e.2 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
  by_cases hu : (⟨e.1, h₁⟩ : Fin n) ∈ D
  · refine Or.inl (Or.inl (List.mem_filter.mpr ⟨?_, by simpa using he₁⟩))
    exact List.mem_map.mpr ⟨⟨e.1, h₁⟩, Finset.mem_toList.mpr hu, rfl⟩
  by_cases hv : (⟨e.2, h₂⟩ : Fin n) ∈ D
  · refine Or.inl (Or.inr (List.mem_filter.mpr ⟨?_, by simpa using he₂⟩))
    exact List.mem_map.mpr ⟨⟨e.2, h₂⟩, Finset.mem_toList.mpr hv, rfl⟩
  refine Or.inr fun hT => ?_
  have hadj : ((Graph (n, E, K)).induce (↑Dᶜ : Set (Fin n))).Adj
      ⟨⟨e.1, h₁⟩, by simpa using hu⟩ ⟨⟨e.2, h₂⟩, by simpa using hv⟩ := by
    change (⟨e.1, h₁⟩ : Fin n) ≠ ⟨e.2, h₂⟩ ∧ ((e.1, e.2) ∈ E ∨ (e.2, e.1) ∈ E)
    exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
  have hc₁ : col e.1 = c ⟨⟨e.1, h₁⟩, by simpa using hu⟩ := by simp [col, h₁, hu]
  have hc₂ : col e.2 = c ⟨⟨e.2, h₂⟩, by simpa using hv⟩ := by simp [col, h₂, hv]
  have hT' : col e.1 = 1 ↔ col e.2 = 1 := by simpa [T, he₁, he₂] using hT
  apply c.valid hadj
  rw [← hc₁, ← hc₂]
  revert hT'
  generalize col e.1 = a
  generalize col e.2 = b
  intro hab
  fin_cases a <;> fin_cases b <;> simp_all

/-! ### Membership in NP -/

private def verify (z : OddCycleTransversalInstance × List ℕ × List ℕ) : Bool :=
  letI : Decidable (WellFormed z.1) := by unfold WellFormed; infer_instance
  decide (WellFormed z.1) && octOk z.1 z.2.1 z.2.2

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify WellFormed octOk
  simp only [← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and, ne_eq, decide_not,
    bne, beq_eq_decide]
  fun_prop

/-- **ODD CYCLE TRANSVERSAL belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem oddCycleTransversal_mem_NP :
    oddCycleTransversalDec ∈ Cslib.Complexity.NP := by
  have hcan := polyCanonical_list polyCanonical_nat
  have hdec := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ OddCycleTransversalFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    (polyCanonical_prod hcan hcan) (polyDecodable_prod hdec hdec)
    ?_ polyVerify ?_ (Polynomial.C 3 * Polynomial.X ^ 2 + 1) ?_
  · intro x
    cases hx : bitDecode (α := OddCycleTransversalInstance) x <;> simp [oddCycleTransversalDec, hx]
  · intro i w h
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, octOk_sound h.2⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨S, T, hok, hS, hT, hSn, hTn⟩ := octOk_complete hw hf
    refine ⟨(S, T), by simp [verify, hw, hok], ?_⟩
    have bound (l : List ℕ) (hl : l.length ≤ 2 * i.2.1.length) (hn : ∀ v ∈ l, v < i.1) :
        (bitEncode l).length ≤ (bitEncode i).length ^ 2 := by
      refine (PolyRaw.length_encode_list_le l (bitEncode i.1).length fun v hv =>
        PolyRaw.length_encode_nat_mono (hn v hv).le).trans ?_
      have := PolyRaw.length_le_encode_list i.2.1
      simp only [sq, PolyRaw.length_encode_prod]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hSlen := bound S hS hSn
    have hTlen := bound T hT hTn
    rw [PolyRaw.length_encode_prod (S, T)]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    omega

end MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal
