/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights belongs to NP

The certificate consists of a list of arcs and three tables that give ranks to the vertices. The
verifier checks that the instance is well formed and that all weights are equal. It takes the arcs
of the instance that are in the list, and checks that their total weight is at least `K`, that two
different ones among them have different heads and different classes, and that each of them goes to
a vertex of larger rank in the first table, so that they form no directed cycle. It also checks that
in the second table every vertex other than zero is the head of an arc of the instance from a vertex
of smaller rank, so that zero reaches every vertex, and the same for the third table and the
reversed arcs, so that every vertex reaches zero.

The vertex count is binary. In a strongly connected digraph every vertex other than zero is the head
of an arc, so the vertex count is at most one more than the number of arcs. This bounds the length
of the tables that `complete` builds, which have one entry for each vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

open MetaMathlibExt BitstringEncoding
open MultipleChoiceBranching (MultipleChoiceBranchingInstance MultipleChoiceBranchingFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ

-- The list `D` has length `n`, and for every `v < n` other than zero, `A` contains a pair `(u, v)`
-- such that the entry of `D` at `u`, or zero if there is none, is smaller than the entry at `v`.
private def Ranks (A : List (ℕ × ℕ)) (n : ℕ) (D : List ℕ) : Prop :=
  D.length = n ∧ ∀ v ∈ List.range D.length, v = 0 ∨ ∃ e ∈ A, e.2 = v ∧ D.getD e.1 0 < D.getD v 0

private def Check (i : MultipleChoiceBranchingInstance) (c : Certificate) : Prop :=
  let A := i.2.1.filter fun a => decide (a ∈ c.1)
  MultipleChoiceBranching.WellFormed i ∧ (∀ a ∈ i.2.1, ∀ b ∈ i.2.1, a.2.2.1 = b.2.2.1) ∧
    Ranks (i.2.1.map fun a => (a.1, a.2.1)) i.1 c.2.2.1 ∧
    Ranks (i.2.1.map fun a => (a.2.1, a.1)) i.1 c.2.2.2 ∧ i.2.2 ≤ (A.map fun a => a.2.2.1).sum ∧
    ∀ a ∈ A, c.2.1.getD a.1 0 < c.2.1.getD a.2.1 0 ∧
      ∀ b ∈ A, a.2.1 ≠ b.2.1 ∧ a.2.2.2 ≠ b.2.2.2 ∨ a = b

private instance instDecidableCheck (i : MultipleChoiceBranchingInstance) (c : Certificate) :
    Decidable (Check i c) := by
  unfold Check MultipleChoiceBranching.WellFormed Ranks
  infer_instance

/-! ### Tables of ranks -/

private theorem acyclic_of_rank {r : ℕ → ℕ → Prop} (d : ℕ → ℕ) (h : ∀ u v, r u v → d u < d v)
    (v : ℕ) : ¬ Relation.TransGen r v v := fun hv => by
  have := Relation.TransGen.lift (p := (· < ·)) d h _ _ hv
  rw [Relation.transGen_eq_self] at this
  exact lt_irrefl _ this

-- The positions in a topological order rank the numbers below `n` for an acyclic relation.
private theorem exists_rank (n : ℕ) {r : ℕ → ℕ → Prop} (h : ∀ v, ¬ Relation.TransGen r v v) :
    ∃ D : List ℕ, D.length = n ∧ (∀ a ∈ D, a < n) ∧
      ∀ u < n, ∀ v < n, r u v → D.getD u 0 < D.getD v 0 := by
  obtain ⟨σ, hσ⟩ := Digraph.IsAcyclic.exists_isTopologicalOrder (G := ⟨fun u v : Fin n => r u v⟩)
    fun v hv => h v (Relation.TransGen.lift (p := r) Fin.val (fun _ _ e => e) _ _ hv)
  refine ⟨List.ofFn fun v => (σ v).val, by simp, fun a ha => ?_, fun u hu v hv huv => ?_⟩
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    simpa using (σ v).isLt
  · simpa [hu, hv] using hσ (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv

private theorem Ranks.reach {A : List (ℕ × ℕ)} {n : ℕ} {D : List ℕ} (h : Ranks A n D)
    (hA : ∀ e ∈ A, e.1 < n) (v : ℕ) (hv : v < n) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ A) 0 v := by
  obtain rfl | ⟨e, he, rfl, hlt⟩ := h.2 v (by simpa [h.1])
  · exact .refl
  · exact (h.reach hA e.1 (hA e he)).tail he
termination_by D.getD v 0

private theorem exists_ranks {A : List (ℕ × ℕ)} {n : ℕ} (hA : ∀ e ∈ A, e.1 < n)
    (h : ∀ v < n, Relation.ReflTransGen (fun x y => (x, y) ∈ A) 0 v) :
    ∃ D, Ranks A n D ∧ ∀ a ∈ D, a < n := by
  -- `R k` holds the ends of the walks of length `k` from zero, and `d v` is the least such
  -- length for `v`.
  let R : ℕ → Set ℕ := Nat.rec {0} fun _ s => {v | ∃ u ∈ s, (u, v) ∈ A}
  let d v := sInf {k | v ∈ R k}
  obtain ⟨D, hl, hD, hlt⟩ := exists_rank n (acyclic_of_rank (r := fun u v => d u < d v) d
    fun _ _ e => e)
  refine ⟨D, ⟨hl, fun v hv => ?_⟩, hD⟩
  rw [List.mem_range, hl] at hv
  have hm : v ∈ R (d v) := Nat.sInf_mem (s := {k | v ∈ R k}) (by
    have hr := h v hv
    clear hv
    induction hr with
    | refl => exact ⟨0, rfl⟩
    | tail _ e ih => exact ih.elim fun k hu => ⟨k + 1, _, hu, e⟩)
  rcases e : d v with _ | k <;> rw [e] at hm
  · exact .inl hm
  · obtain ⟨u, hu, huv⟩ := hm
    exact .inr ⟨_, huv, rfl, hlt u (hA _ huv) v hv (e ▸ Nat.lt_succ_of_le (Nat.sInf_le hu))⟩

/-! ### Correctness of the certificate -/

private theorem sound {i : MultipleChoiceBranchingInstance} {c : Certificate} (h : Check i c) :
    WellFormed i ∧ MultipleChoiceBranchingFeasible i := by
  obtain ⟨hw, he, hD, hR, hK, hT⟩ := h
  refine ⟨⟨hw, fun u hu v hv => ?_, he⟩, _, List.filter_sublist, hK,
    fun a ha b hb e => ((hT a ha).2 b hb).resolve_left fun h => h.1 e,
    acyclic_of_rank (fun v => c.2.1.getD v 0) ?_,
    fun a ha b hb e => ((hT a ha).2 b hb).resolve_left fun h => h.2 e⟩
  · have hu := Relation.reflTransGen_swap.mp
      (hR.reach (List.forall_mem_map.mpr fun a ha => (hw.2.1 a ha).2.1) u hu)
    have hv := hD.reach (List.forall_mem_map.mpr fun a ha => (hw.2.1 a ha).1) v hv
    exact .trans (by simpa [and_comm] using hu) (by simpa using hv)
  · rintro _ _ ⟨a, ha, rfl, rfl⟩
    exact (hT a ha).1

private theorem complete {i : MultipleChoiceBranchingInstance} (hw : WellFormed i)
    (hf : MultipleChoiceBranchingFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ 25 * (bitEncode i).length ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hs, he⟩ := hw
  obtain ⟨A, hA, hK, hh, ha, hc⟩ := hf
  have hlt := hw.2.1
  have hEA : E.filter (fun a => decide (a ∈ A)) = A := by
    have h := hA.filter fun a => decide (a ∈ A)
    rw [List.filter_eq_self.mpr (by simp)] at h
    have h' : E.filter (fun a => decide (a ∈ A)) ⊆ A := fun a ha =>
      of_decide_eq_true (List.mem_filter.mp ha).2
    exact (h.eq_of_length_le (((List.Nodup.of_map _ hw.1).filter _).subperm h').length_le).symm
  obtain ⟨H, hHl, hHn, hH⟩ := exists_rank n ha
  obtain ⟨D, hD, hDn⟩ := exists_ranks (A := E.map fun a => (a.1, a.2.1)) (n := n)
    (List.forall_mem_map.mpr fun a ha => (hlt a ha).1) fun v hv => by
      simpa using hs 0 (Nat.zero_lt_of_lt hv) v hv
  obtain ⟨R, hR, hRn⟩ := exists_ranks (A := E.map fun a => (a.2.1, a.1)) (n := n)
    (List.forall_mem_map.mpr fun a ha => (hlt a ha).2.1) fun v hv => by
      simpa [Function.swap, and_comm] using
        Relation.reflTransGen_swap.mpr (hs v hv 0 (Nat.zero_lt_of_lt hv))
  refine ⟨(A, H, D, R), ⟨hw, he, hD, hR, ?_, ?_⟩, ?_⟩
  · simpa only [hEA] using hK
  · simp only [hEA]
    refine fun a h => ⟨hH _ (hlt a (hA.subset h)).1 _ (hlt a (hA.subset h)).2.1 ⟨a, h, rfl, rfl⟩,
      fun b h' => or_iff_not_imp_right.mpr fun hab => ⟨fun e => hab (hh a h b h' e),
        fun e => hab (hc a h b h' e)⟩⟩
  -- Every vertex other than zero is the head of an arc, which bounds the length of the tables.
  have hn : n ≤ E.length + 1 := by
    have h : List.range n ⊆ 0 :: E.map fun a => a.2.1 := fun v hv => by
      obtain rfl | ⟨_, he, rfl, -⟩ := hD.2 v (hD.1.symm ▸ hv)
      · exact List.mem_cons_self
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    simpa using (List.nodup_range.subperm h).length_le
  have hE := PolyRaw.length_le_encode_list E
  obtain ⟨X, hX⟩ : ∃ X, X = (bitEncode (n, E, K)).length := ⟨_, rfl⟩
  rw [← hX]
  simp only [PolyRaw.length_encode_prod] at hX ⊢
  have size {β : Type} [BitstringEncoding β] (l : List β) (hl : l.length ≤ E.length + 1)
      (h : ∀ x ∈ l, (bitEncode x).length ≤ X) : (bitEncode l).length ≤ X * (2 * X + 1) :=
    (PolyRaw.length_encode_list_le l X h).trans (Nat.mul_le_mul_right _ (by omega))
  have table (l : List ℕ) (hl : l.length = n) (h : ∀ a ∈ l, a < n) :=
    size l (by omega) fun a ha => (PolyRaw.length_encode_nat_mono (h a ha).le).trans (by omega)
  have h₁ := size A (hA.length_le.trans (Nat.le_succ _)) fun a ha =>
    (PolyRaw.length_encode_mem_le (l := E) (hA.subset ha)).trans (by omega)
  have h₂ := table H hHl hHn
  have h₃ := table D hD.1 hDn
  have h₄ := table R hR.1 hRn
  nlinarith

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun q : MultipleChoiceBranchingInstance × Certificate =>
    decide (Check q.1 q.2) := by
  simp only [Check, MultipleChoiceBranching.WellFormed, Ranks, ← List.dedup_eq_self, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem multipleChoiceBranchingStronglyConnectedEqualWeights_mem_NP :
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ca := polyCanonical_list
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn)))
  have da := polyDecodable_list
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn)))
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ca cn))
    (polyDecodable_prod dn (polyDecodable_prod da dn))
    (polyCanonical_prod ca (polyCanonical_prod cl (polyCanonical_prod cl cl)))
    (polyDecodable_prod da (polyDecodable_prod dl (polyDecodable_prod dl dl)))
    (P := fun i => WellFormed i ∧ MultipleChoiceBranchingFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (25 * Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := MultipleChoiceBranchingInstance) x <;>
      simp [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights
