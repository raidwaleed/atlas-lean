/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Monopolar graph recognition belongs to NP

For a well-formed instance with a monopolar partition, listing the edge endpoints in the
independent part gives an accepted certificate of at most quadratic bit length in the
canonical encoding length of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ## Checking both directions of each edge -/

-- No edge lies in the listed part. In its complement, every two-step walk either
-- returns to its start or has adjacent endpoints.
private def Passes (E : List (ℕ × ℕ)) (A : List ℕ) : Prop :=
  let arcs := E ++ E.map Prod.swap
  ∀ e ∈ arcs, ¬(e.1 ∈ A ∧ e.2 ∈ A) ∧
    (e.1 ∈ A ∨ e.2 ∈ A ∨ ∀ f ∈ arcs, f.1 = e.2 →
      f.2 ∈ A ∨ e.1 = f.2 ∨ (e.1, f.2) ∈ arcs)

private def verify (q : MonopolarGraphRecognitionInstance × List ℕ) : Bool :=
  @decide (WellFormed q.1 ∧ Passes q.1.2 q.2) (by unfold WellFormed Passes; infer_instance)

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [WellFormed, Passes, ← List.dedup_eq_self, List.decide_forall_mem, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, decide_implies, dite_eq_ite]
  have hswap : PolyRaw (Prod.swap : ℕ × ℕ → ℕ × ℕ) := PolyRaw.pair PolyRaw.snd PolyRaw.fst
  fun_prop

/-! ## Correctness of the partition check -/

private theorem cluster_of_two_steps {V : Type*} {G : SimpleGraph V}
    (h : ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w) :
    ClusterDeletion.IsClusterGraph G := by
  rintro u w hne ⟨p⟩
  induction p with
  | nil => exact (hne rfl).elim
  | @cons u v w huv _ ih =>
    by_cases hvw : v = w
    · exact hvw ▸ huv
    · exact h u v w huv (ih hvw) hne

private theorem feasible_of_passes {i : MonopolarGraphRecognitionInstance} {A : List ℕ}
    (h : Passes i.2 A) : MonopolarGraphRecognitionFeasible i := by
  simp only [Passes, Prod.forall, List.mem_append, List.mem_map_swap] at h
  let S : Set (Fin i.1) := {v | v.val ∈ A}
  refine ⟨S, ?_, cluster_of_two_steps ?_⟩
  · intro u hu v hv _ huv
    exact (h u v huv.2).1 ⟨hu, hv⟩
  · intro u v z huv hvz hne
    have hc := ((h u.val v.val huv.2).2.resolve_left u.property).resolve_left v.property
    have hz := (hc v.val z.val hvz.2 rfl).resolve_left z.property
    have hn : u.val ≠ z.val := fun he => hne (Subtype.ext he)
    exact ⟨hn, hz.resolve_left (fun he => hn (Fin.ext he))⟩

private theorem passes_of_partition {i : MonopolarGraphRecognitionInstance} (hi : WellFormed i)
    {S : Set (Fin i.1)} (hs : (Graph i).IsIndepSet S)
    (hc : ClusterDeletion.IsClusterGraph ((Graph i).induce Sᶜ)) {A : List ℕ}
    (ha : ∀ u v, (Graph i).Adj u v → (u.val ∈ A ↔ u ∈ S)) : Passes i.2 A := by
  have liftEdge : ∀ x y, (x, y) ∈ i.2 ∨ (y, x) ∈ i.2 →
      ∃ u v, (Graph i).Adj u v ∧ u.val = x ∧ v.val = y := by
    have f : ∀ x y, (x, y) ∈ i.2 → ∃ u v, (Graph i).Adj u v ∧ u.val = x ∧ v.val = y := by
      intro x y hxy
      obtain ⟨hx, hy, hne, -⟩ := hi.2 _ hxy
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨fun e => hne (congrArg Fin.val e), .inl hxy⟩, rfl, rfl⟩
    rintro x y (h | h)
    · exact f x y h
    · obtain ⟨v, u, hvu, hy, hx⟩ := f _ _ h
      exact ⟨u, v, hvu.symm, hx, hy⟩
  simp only [Passes, Prod.forall, List.mem_append, List.mem_map_swap]
  intro x y hxy
  obtain ⟨u, v, huv, rfl, rfl⟩ := liftEdge _ _ hxy
  rw [ha u v huv, ha v u huv.symm]
  refine ⟨fun h => hs h.1 h.2 huv.ne huv, ?_⟩
  apply or_iff_not_imp_left.mpr
  intro hu
  apply or_iff_not_imp_left.mpr
  rintro hv _ z hyz rfl
  obtain ⟨t, s, hts, ht, rfl⟩ := liftEdge _ _ hyz
  obtain rfl := Fin.ext ht
  rw [ha s t hts.symm]
  apply or_iff_not_imp_left.mpr
  intro hsz
  apply or_iff_not_imp_left.mpr
  intro hne
  let G := (Graph i).induce Sᶜ
  have h₁ : G.Adj ⟨u, hu⟩ ⟨t, hv⟩ := huv
  have h₂ : G.Adj ⟨t, hv⟩ ⟨s, hsz⟩ := hts
  exact (hc _ _ (fun h => hne (congrArg (fun a : ↥(Sᶜ) => a.val.val) h))
    (h₁.reachable.trans h₂.reachable)).2

/-! ## A certificate of quadratic bit length -/

private noncomputable def bound : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)

private theorem short_certificate {i : MonopolarGraphRecognitionInstance}
    (hi : WellFormed i) (hf : MonopolarGraphRecognitionFeasible i) :
    ∃ A, verify (i, A) = true ∧ (bitEncode A).length ≤ bound.eval (bitEncode i).length := by
  classical
  obtain ⟨S, hs, hc⟩ := hf
  let ends := i.2.map Prod.fst ++ i.2.map Prod.snd
  let A := ends.filter fun a => decide (∃ u ∈ S, u.val = a)
  have hmem (a : ℕ) : a ∈ A ↔ a ∈ ends ∧ ∃ u ∈ S, u.val = a := by simp [A]
  refine ⟨A, ?_, ?_⟩
  · simp only [verify, decide_eq_true_eq]
    refine ⟨hi, passes_of_partition hi hs hc ?_⟩
    intro u v huv
    rw [hmem]
    constructor
    · rintro ⟨-, t, ht, htu⟩
      exact (Fin.ext htu : t = u) ▸ ht
    · intro hu
      refine ⟨?_, u, hu, rfl⟩
      rcases huv.2 with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem h)
      · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · have he := (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
    have ha : A.length ≤ 2 * (bitEncode i).length := by
      apply List.length_filter_le _ _ |>.trans
      simp only [ends, List.length_append, List.length_map]
      omega
    simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one]
    refine (PolyRaw.length_encode_list_le A (bitEncode i).length ?_).trans
      (Nat.mul_le_mul_right _ ha)
    intro a h
    obtain ⟨u, -, rfl⟩ := ((hmem a).mp h).2
    exact (PolyRaw.length_encode_nat_mono u.isLt.le).trans (PolyRaw.length_encode_fst_le i)

/-- **MONOPOLAR GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem monopolarGraphRecognition_mem_NP :
    monopolarGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MonopolarGraphRecognitionFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyVerify ?_ bound (fun _ h => short_certificate h.1 h.2)
  · intro x
    cases hx : bitDecode (α := MonopolarGraphRecognitionInstance) x <;>
      simp [monopolarGraphRecognitionDec, hx]
  · intro i A h
    simp only [verify, decide_eq_true_eq] at h
    exact ⟨h.1, feasible_of_passes h.2⟩

end MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition
