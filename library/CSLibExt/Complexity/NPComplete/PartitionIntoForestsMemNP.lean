/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoForestsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# PARTITION INTO FORESTS belongs to NP

Label each vertex with a block and a rank, so that no vertex has two different neighbors in
its own block whose ranks are at most its own. A highest-ranked vertex of a cycle within a block
would have two such neighbors. Conversely, in a finite forest the distances from one chosen root
in each component are such ranks.

The vertex count is binary, so only edge endpoints are labelled: a yes-instance has an accepted
certificate with two labels per listed edge. Isolated vertices may join block zero. The
verifier is a Boolean test on the decoded instance and certificate, which also checks that the
instance is well formed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### Ranks in a forest -/

-- In a finite acyclic graph, let `d v` be the distance to `v` from a chosen root of its component.
-- Then `d v` is at most the number of vertices, and `v` has at most one neighbor `w` with
-- `d w ≤ d v`.
private theorem exists_ranks {V : Type} [Finite V] {G : SimpleGraph V} (h : G.IsAcyclic) :
    ∃ d : V → ℕ, (∀ v, d v ≤ Nat.card V) ∧
      ∀ v w z, G.Adj v w → G.Adj v z → d w ≤ d v → d z ≤ d v → w = z := by
  have := Fintype.ofFinite V
  let root (v : V) : V := (G.connectedComponentMk v).out
  have path (v : V) : ∃ p : G.Walk (root v) v, p.IsPath ∧ p.length = G.dist (root v) v :=
    (SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).out_eq).exists_path_of_dist
  refine ⟨fun v => G.dist (root v) v, fun v => ?_, fun v w z hw hz lw lz => ?_⟩
  · obtain ⟨p, hp, hl⟩ := path v
    exact hl.symm.trans_le (hp.length_lt.le.trans_eq Nat.card_eq_fintype_card.symm)
  obtain ⟨p, hp, hl⟩ := path v
  have last {w : V} (a : G.Adj v w) (hle : G.dist (root w) w ≤ G.dist (root v) v) :
      w = p.penultimate := by
    refine h.eq_penultimate_of_adj_end hp a (by_contra fun hn => ?_)
    have hr : root w = root v := congrArg (fun c => c.out)
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj a.symm)
    obtain ⟨q, hq, hql⟩ := (p.concat a).reachable.exists_path_of_dist
    have hlen := congrArg (fun q => q.val.length)
      ((h.subsingleton_path _ _).elim ⟨q, hq⟩ ⟨_, hp.concat hn a⟩)
    rw [hr] at hle
    simp only [SimpleGraph.Walk.length_concat] at hlen
    omega
  exact (last hw lw).trans (last hz lz).symm

public theorem forestOfRanks {V : Type} {G : SimpleGraph V} (d : V → ℕ)
    (unique : ∀ v w z, G.Adj v w → G.Adj v z → d w ≤ d v → d z ≤ d v → w = z) :
    G.IsAcyclic := by
  classical
  intro a c hc
  obtain ⟨v, hv, hmax⟩ := c.support.toFinset.exists_max_image d
    ⟨a, List.mem_toFinset.mpr c.start_mem_support⟩
  have hmem := List.mem_toFinset.mp hv
  let q := c.rotate v hmem
  have hq : q.IsCycle := hc.rotate hmem
  have le (i : ℕ) : d (q.getVert i) ≤ d v :=
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff v hmem).mp (q.getVert_mem_support i)))
  exact hq.snd_ne_penultimate (unique v _ _ (q.adj_snd hq.not_nil)
    (q.adj_penultimate hq.not_nil).symm (le 1) (le (q.length - 1)))

/-! ### The certificate -/

-- Every listed edge in both directions.
private def arcs (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E ++ E.map fun e => (e.2, e.1)

-- The certificate `w` lists a label `(block, rank)` for the first vertex of each arc of `E`. The
-- label of `v` is the entry at the first arc that starts at `v`, or `(0, 0)` when there is none.
private def label (E w : List (ℕ × ℕ)) (v : ℕ) : ℕ × ℕ :=
  w.getD (((arcs E).map fun e => e.1).idxOf v) (0, 0)

-- For every arc, the block of its first vertex is below the bound, and that vertex has at most one
-- neighbor in the same block whose rank is at most its own.
private def Valid (i : PartitionIntoForestsInstance) (r : ℕ → ℕ × ℕ) : Prop :=
  ∀ e ∈ arcs i.2.1, (r e.1).1 < i.2.2 ∧ ∀ f ∈ arcs i.2.1, e.1 = f.1 →
    (r e.2).1 = (r e.1).1 → (r f.2).1 = (r e.1).1 →
    (r e.2).2 ≤ (r e.1).2 → (r f.2).2 ≤ (r e.1).2 → e.2 = f.2

private theorem sound {i : PartitionIntoForestsInstance} {r : ℕ → ℕ × ℕ} (hK : 0 < i.2.2)
    (h : Valid i r) : PartitionIntoForestsFeasible i := by
  have arc {u v : Fin i.1} (a : (Graph i).Adj u v) : (u.val, v.val) ∈ arcs i.2.1 := by
    simpa [arcs] using a.2
  refine ⟨_, le_rfl, fun v => ⟨(r v).1 % i.2.2, Nat.mod_lt _ hK⟩,
    fun j => forestOfRanks (fun v => (r v.val.val).2) ?_⟩
  rintro ⟨v, rfl⟩ ⟨w, hw⟩ ⟨z, hz⟩ aw az lw lz
  have block {u : Fin i.1} (a : (Graph i).Adj v u) (hu : (r u).1 % i.2.2 = (r v).1 % i.2.2) :
      (r u).1 = (r v).1 := by
    rwa [Nat.mod_eq_of_lt (h _ (arc a)).1, Nat.mod_eq_of_lt (h _ (arc a.symm)).1] at hu
  exact Subtype.ext (Fin.ext ((h _ (arc aw)).2 _ (arc az) rfl (block aw (congrArg Fin.val hw))
    (block az (congrArg Fin.val hz)) lw lz))

-- A well-formed yes-instance has a valid certificate of encoded length at most three times the
-- square of the encoded length of the instance.
private theorem complete {i : PartitionIntoForestsInstance} (hw : WellFormed i)
    (hf : PartitionIntoForestsFeasible i) :
    ∃ w, Valid i (label i.2.1 w) ∧ (bitEncode w).length ≤ 3 * (bitEncode i).length ^ 2 := by
  obtain ⟨hg, hK, hn⟩ := hw
  obtain ⟨k, hk, c, hc⟩ := hf
  have : NeZero i.1 := ⟨(hK.trans_le hn).ne'⟩
  choose d hd hu using fun j => exists_ranks (hc j)
  let r (v : Fin i.1) : ℕ × ℕ := ((c v).val, d (c v) ⟨v, rfl⟩)
  have hr (v : Fin i.1) (j : Fin k) (e : c v = j) : (r v).2 = d j ⟨v, e⟩ := by
    subst e
    rfl
  let ends := (arcs i.2.1).map fun e => e.1
  let w := ends.map fun v => r (Fin.ofNat i.1 v)
  have lab (v : Fin i.1) (h : v.val ∈ ends) : label i.2.1 w v = r v := by
    simp only [label, w, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_idxOf h]
    exact congrArg r (Fin.ext (Nat.mod_eq_of_lt v.isLt))
  have arc {e : ℕ × ℕ} (he : e ∈ arcs i.2.1) : ∃ u v : Fin i.1, e = (u.val, v.val) ∧
      (Graph i).Adj u v ∧ label i.2.1 w u = r u ∧ label i.2.1 w v = r v := by
    obtain ⟨a, b⟩ := e
    have he' : (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1 := by simpa [arcs] using he
    have hs : (b, a) ∈ arcs i.2.1 := by simpa [arcs] using he'.symm
    obtain ⟨ha, hb, hab⟩ : a < i.1 ∧ b < i.1 ∧ a ≠ b := by
      rcases he' with h | h <;> have := hg.2 _ h <;> grind
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl, ⟨fun h => hab (congrArg Fin.val h), he'⟩,
      lab _ (List.mem_map.mpr ⟨_, he, rfl⟩), lab _ (List.mem_map.mpr ⟨_, hs, rfl⟩)⟩
  refine ⟨w, fun e he => ?_, ?_⟩
  · obtain ⟨u, v, rfl, a, hu', hv⟩ := arc he
    refine ⟨?_, fun f hf' => ?_⟩
    · rw [hu']
      exact (c u).isLt.trans_le hk
    obtain ⟨u', z, rfl, a', -, hz⟩ := arc hf'
    rintro (e : u.val = u'.val)
    obtain rfl := Fin.ext e
    dsimp only
    rw [hu', hv, hz]
    intro ev ez lv lz
    rw [hr v _ (Fin.ext ev)] at lv
    rw [hr z _ (Fin.ext ez)] at lz
    exact congrArg (fun x => x.val.val)
      (hu (c u) ⟨u, rfl⟩ ⟨v, Fin.ext ev⟩ ⟨z, Fin.ext ez⟩ a a' lv lz)
  · have hlen : (bitEncode w).length ≤ w.length * (2 * (3 * i.1.size + 1) + 1) := by
      refine length_bitEncode_list_le fun a ha => ?_
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      have hc' := Nat.size_le_size ((c (Fin.ofNat i.1 x)).isLt.le.trans (hk.trans hn))
      have hd' := Nat.size_le_size ((hd (c (Fin.ofNat i.1 x)) ⟨_, rfl⟩).trans
        ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_fin _)))
      simp only [r, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hL : w.length ≤ (bitEncode i).length ∧ 2 * i.1.size + 1 ≤ (bitEncode i).length := by
      have := length_le_length_bitEncode i.2.1
      simp only [w, ends, arcs, List.length_map, List.length_append, length_bitEncode_prod,
        BinaryNatEncoding.length_bitEncode]
      omega
    nlinarith [Nat.mul_le_mul hL.1 hL.2]

/-! ### Polynomial-time verification -/

open Classical in
private theorem polyCheck : PolyRaw fun z : PartitionIntoForestsInstance × List (ℕ × ℕ) =>
    decide (WellFormed z.1 ∧ Valid z.1 (label z.1.2.1 z.2)) := by
  simp only [WellFormed, Valid, label, arcs, ne_eq, ← List.dedup_eq_self, ← Nat.not_lt,
    List.decide_forall_mem, Bool.decide_and, decide_not]
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

/-- **PARTITION INTO FORESTS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoForests_mem_NP :
    partitionIntoForestsDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod cn cn)
  have dl := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PartitionIntoForestsFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cl cn))
    (polyDecodable_prod dn (polyDecodable_prod dl dn)) cl dl (fun x => ?_) polyCheck
    (fun i w h => (of_decide_eq_true h).imp_right (sound (of_decide_eq_true h).1.2.1))
    (Polynomial.C 3 * Polynomial.X ^ 2) fun i ⟨hw, hf⟩ => ?_
  · unfold partitionIntoForestsDec
    cases bitDecode (α := PartitionIntoForestsInstance) x <;> simp
  · obtain ⟨w, h, hl⟩ := complete hw hf
    exact ⟨w, decide_eq_true ⟨hw, h⟩, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests
