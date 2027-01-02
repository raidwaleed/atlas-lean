/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CographEdgeDeletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Flatten

/-!
# COGRAPH EDGE DELETION belongs to NP

The certificate gives the deleted edges and caches their complement in the input list.
Both lists can be chosen as sublists, keeping the certificate linear even for binary vertex
counts. We check the partition on ordered pairs, so changing an edge's orientation cannot
hide it. The remaining list goes directly to the fixed induced-subgraph test: every vertex
of the four-vertex path has a neighbour, so searching just the listed endpoints suffices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion

open MetaMathlibExt.BitstringEncoding SimpleGraph
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)

/-- Each listed pair represents exactly one edge, with no collisions under reversal. -/
private theorem count_edges {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K)) :
    (edgeGraph n E).edgeSet.ncard = E.length := by
  have hm {e} (h : e ∈ (E.toFinset : Set (ℕ × ℕ))) : e ∈ E := List.mem_toFinset.mp h
  rw [← List.toFinset_card_of_nodup hw.1, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e he => s((⟨e.1, (hw.2 e (hm he)).1⟩ : Fin n),
    (⟨e.2, (hw.2 e (hm he)).2.1⟩ : Fin n))) ?_ ?_ ?_
  · intro e he
    exact ⟨fun h => (hw.2 e (hm he)).2.2.1 (congrArg Fin.val h), Or.inl (hm he)⟩
  · intro e f he hf h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
    · have hs : (e.2, e.1) = f := Prod.ext (congrArg Fin.val h₂) (congrArg Fin.val h₁)
      exact ((hw.2 e (hm he)).2.2.2 (hs.symm ▸ hm hf)).elim
  · intro z hz
    induction z using Sym2.ind with
    | mk a b =>
      rw [mem_edgeSet, edgeGraph, fromRel_adj] at hz
      rcases hz.2 with h | h
      · exact ⟨(a.val, b.val), List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨(b.val, a.val), List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private def Split (E D R : Edges) : Prop :=
  D ⊆ E ∧ R ⊆ E ∧ ∀ e ∈ E, (e ∈ D ↔ e ∉ R)

private theorem sound_split {n K : ℕ} {E D R : Edges} (hw : WellFormed (n, E, K))
    (hr : WellFormed (n, R, n)) (hs : Split E D R) (hk : D.length ≤ K)
    (hp : ¬ (pathGraph 4).IsIndContained (edgeGraph n R)) :
    CographEdgeDeletionFeasible (n, E, K) := by
  have hle : edgeGraph n R ≤ edgeGraph n E := by
    intro a b h
    exact ⟨h.1, h.2.imp (@hs.2.1 _) (@hs.2.1 _)⟩
  refine ⟨edgeGraph n R, hle, ?_, hp⟩
  have sub : E ⊆ D ++ R := by
    intro e he
    rw [List.mem_append, hs.2.2 e he]
    exact (em _).symm
  have hl : E.length ≤ (D ++ R).length := hw.1.length_le_of_subset sub
  rw [List.length_append] at hl
  change ((edgeGraph n E).edgeSet \ (edgeGraph n R).edgeSet).ncard ≤ K
  have h := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hle)
  rw [count_edges hw, count_edges hr] at h
  omega

/-- Filtering preserves the orientation chosen for each input edge. -/
private theorem complete_split {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K))
    (hf : CographEdgeDeletionFeasible (n, E, K)) :
    ∃ D R : Edges, D.Sublist E ∧ R.Sublist E ∧ WellFormed (n, R, n) ∧ Split E D R ∧
      D.length ≤ K ∧ ¬ (pathGraph 4).IsIndContained (edgeGraph n R) := by
  classical
  obtain ⟨H, hle, hk, hp⟩ := hf
  let keep : ℕ × ℕ → Bool := fun e => decide (s(e.1, e.2) ∈ Sym2.map Fin.val '' H.edgeSet)
  let R := E.filter keep
  let D := E.filter (fun e => !keep e)
  have hr : R.Sublist E := List.filter_sublist
  have hd : D.Sublist E := List.filter_sublist
  have wr : WellFormed (n, R, n) := by
    refine ⟨hw.1.sublist hr, fun e he => ?_⟩
    obtain ⟨ha, hb, hn, hs⟩ := hw.2 e (hr.subset he)
    exact ⟨ha, hb, hn, fun h => hs (hr.subset h)⟩
  have eq : edgeGraph n R = H := by
    ext a b
    have test (u v : Fin n) : keep (u.val, v.val) = true ↔ H.Adj u v := by
      change decide (Sym2.map Fin.val s(u, v) ∈ Sym2.map Fin.val '' H.edgeSet) = true ↔ _
      simp only [decide_eq_true_eq, Set.mem_image, (Sym2.map.injective Fin.val_injective).eq_iff,
        exists_eq_right, mem_edgeSet]
    rw [edgeGraph, fromRel_adj]
    simp only [R, List.mem_filter, test]
    constructor
    · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · exact h.symm
    · intro h
      exact ⟨h.ne, (hle h).2.imp (fun he => ⟨he, h⟩) (fun he => ⟨he, h.symm⟩)⟩
  refine ⟨D, R, hd, hr, wr, ⟨hd.subset, hr.subset, fun e he => by simp [D, R, he]⟩, ?_,
    by rwa [eq]⟩
  have hc := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hle)
  have hR : H.edgeSet.ncard = R.length := eq ▸ count_edges wr
  have hE : (Graph (n, E, K)).edgeSet.ncard = E.length := count_edges hw
  rw [hR, hE] at hc
  have hl : E.length = R.length + D.length := E.length_eq_length_filter_add keep
  change ((Graph (n, E, K)).edgeSet \ H.edgeSet).ncard ≤ K at hk
  omega

-- Orient the two end edges in path order. The middle edge must be present and all
-- three chords absent. Only this search, not the partition test, uses both orientations.
private def hasPath (E : Edges) : Bool :=
  let A := E ++ E.map Prod.swap
  A.any fun p => A.any fun q =>
    decide ((p.2, q.1) ∈ A ∧ (p.1, q.1) ∉ A ∧ (p.1, q.2) ∉ A ∧ (p.2, q.2) ∉ A)

private theorem hasPath_iff {n : ℕ} {E : Edges} (hw : WellFormed (n, E, n)) :
    hasPath E = true ↔ (pathGraph 4).IsIndContained (edgeGraph n E) := by
  let A := E ++ E.map Prod.swap
  let G := edgeGraph n E
  have both (a b : ℕ) : (a, b) ∈ A ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
    rw [List.mem_append, List.mem_map_swap]
  have ends (a b : ℕ) (h : (a, b) ∈ A) : a < n ∧ b < n ∧ a ≠ b := by
    rcases (both a b).mp h with h | h
    · obtain ⟨ha, hb, hn, -⟩ := hw.2 _ h
      exact ⟨ha, hb, hn⟩
    · obtain ⟨hb, ha, hn, -⟩ := hw.2 _ h
      exact ⟨ha, hb, hn.symm⟩
  have mem (a b : Fin n) : (a.val, b.val) ∈ E ++ E.map Prod.swap ↔ G.Adj a b :=
    ⟨fun h => ⟨fun he => (ends _ _ h).2.2 (congrArg Fin.val he), (both _ _).mp h⟩,
      fun h => (both _ _).mpr h.2⟩
  have lift (e : ℕ × ℕ) (he : e ∈ A) : ∃ a b : Fin n, e = (a.val, b.val) ∧ G.Adj a b := by
    obtain ⟨ha, hb, -⟩ := ends e.1 e.2 he
    exact ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl, (mem _ _).mp he⟩
  simp only [hasPath, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    obtain ⟨a, b, rfl, hab⟩ := lift p hp
    obtain ⟨c, d, rfl, hcd⟩ := lift q hq
    simp only [mem] at h
    obtain ⟨hbc, hac, had, hbd⟩ := h
    let f : Fin 4 → Fin n := ![a, b, c, d]
    have adj : ∀ i j, G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
      simp [Fin.forall_fin_succ, f, pathGraph_adj, hab, hbc, hcd, hab.symm, hbc.symm,
        hcd.symm, hac, had, hbd, mt Adj.symm hac, mt Adj.symm had, mt Adj.symm hbd]
    -- The four vertices have distinct neighborhoods, so `f` is injective.
    have ext : ∀ i j : Fin 4, (∀ k, (pathGraph 4).Adj i k ↔ (pathGraph 4).Adj j k) → i = j :=
      by decide
    refine ⟨⟨⟨f, fun i j hij => ext i j fun k => ?_⟩, adj _ _⟩⟩
    rw [← adj, ← adj, hij]
  · rintro ⟨f⟩
    have edge (i j : Fin 4) : ((f i).val, (f j).val) ∈ A ↔ (pathGraph 4).Adj i j :=
      (mem _ _).trans f.map_adj_iff
    exact ⟨_, (edge 0 1).mpr (by decide), _, (edge 2 3).mpr (by decide),
      (edge 1 2).mpr (by decide), mt (edge 0 2).mp (by decide), mt (edge 0 3).mp (by decide),
      mt (edge 1 3).mp (by decide)⟩

private def simpleB (n : ℕ) (E : Edges) : Bool :=
  decide (E.dedup = E) && E.all fun e =>
    decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)

private def partitionB (E D R : Edges) : Bool :=
  D.all (fun e => decide (e ∈ E)) && R.all (fun e => decide (e ∈ E)) &&
    E.all (fun e => decide (e ∈ D ↔ e ∉ R))

private def check (z : CographEdgeDeletionInstance × Edges × Edges) : Bool :=
  simpleB z.1.1 z.1.2.1 && simpleB z.1.1 z.2.2 && partitionB z.1.2.1 z.2.1 z.2.2 &&
    !decide (z.1.2.2 < z.2.1.length) && !hasPath z.2.2

private theorem check_iff {n K : ℕ} {E D R : Edges} :
    check ((n, E, K), D, R) = true ↔ WellFormed (n, E, K) ∧ WellFormed (n, R, n) ∧ Split E D R ∧
      D.length ≤ K ∧ ¬ (pathGraph 4).IsIndContained (edgeGraph n R) := by
  have simple (F : Edges) (k : ℕ) : simpleB n F = true ↔ WellFormed (n, F, k) := by
    simp only [simpleB, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
      List.all_eq_true, WellFormed]
  have part : partitionB E D R = true ↔ Split E D R := by
    simp only [partitionB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Split, List.subset_def, and_assoc]
  simp only [check, Bool.and_eq_true, simple E K, simple R n, part, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq, not_lt, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun hr => by rw [hasPath_iff hr]

private theorem polyCheck : PolyRaw check := by
  unfold check simpleB partitionB hasPath Prod.swap
  simp only [Bool.decide_and, ne_eq, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, decide_not]
  fun_prop

/-- **COGRAPH EDGE DELETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cographEdgeDeletion_mem_NP :
    cographEdgeDeletionDec ∈ Cslib.Complexity.NP := by
  have hc : PolyCanonical Edges :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CographEdgeDeletionFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    (polyCanonical_prod hc hc) (polyDecodable_prod hd hd) ?_ polyCheck ?_
    (Polynomial.C 2 * Polynomial.X) ?_
  · intro x
    cases hx : bitDecode (α := CographEdgeDeletionInstance) x <;> simp [cographEdgeDeletionDec, hx]
  · rintro ⟨n, E, K⟩ ⟨D, R⟩ h
    obtain ⟨hw, wr, hs, hk, hp⟩ := check_iff.mp h
    exact ⟨hw, sound_split hw wr hs hk hp⟩
  · rintro ⟨n, E, K⟩ ⟨hw, hf⟩
    obtain ⟨D, R, hD, hR, wr, hs, hk, hp⟩ := complete_split hw hf
    refine ⟨(D, R), check_iff.mpr ⟨hw, wr, hs, hk, hp⟩, ?_⟩
    have mono {F : Edges} (h : F.Sublist E) : (bitEncode F).length ≤ (bitEncode E).length :=
      ((h.map bitEncode).map delimit).flatten.length_le
    have := mono hD
    have := mono hR
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion
