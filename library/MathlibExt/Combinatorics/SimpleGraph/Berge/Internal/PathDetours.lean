/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Berge.OuterPath

/-! # Parity of paths closed by a short detour

Let two disjoint induced paths in a Berge graph be joined by exactly two edges, one between their
first vertices and one between their last vertices. If the second path has an edge and the two
lengths add up to at least two, then the paths form a hole and their lengths have the same parity
(`IsBerge.even_of_ends`). So the length of an induced path is odd if it has an edge and two further
vertices close it to a hole; it is even, odd or even if three, four or five further vertices do.
-/

@[expose] public section

namespace SimpleGraph

open Berge Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/- In a Berge graph let disjoint induced paths of lengths `N` and `R` have just two cross edges,
joining their first vertices and their last vertices respectively. If `R ≥ 1` and `N + R ≥ 2`, the
sum `N + R` is even. -/
theorem IsBerge.even_of_ends (hG : IsBerge G) {f g : ℕ → V} {N R : ℕ} (hf : InducedSeq G f N)
    (hg : InducedSeq G g R) (r1 : 1 ≤ R) (two : 2 ≤ N + R)
    (apart : ∀ i ≤ N, ∀ j ≤ R, f i ≠ g j ∧
      (G.Adj (f i) (g j) ↔ i = 0 ∧ j = 0 ∨ i = N ∧ j = R)) : Even (N + R) := by
  -- all vertices but the first one of the second path, in order around the hole
  have back : InducedSeq G (fun j => g (R - j)) (R - 1) := hg.reverse.take (by omega)
  have long := hf.join back fun i hi j hj => ⟨(apart i hi _ (by omega)).1,
    (apart i hi _ (by omega)).2.trans (by omega)⟩
  rw [show N + (R - 1) + 1 = N + R by omega] at long
  refine hG.even_of_close long two (z := g 0) (fun i hi => ?_) fun i hi => ?_
  · by_cases h : i ≤ N
    · rw [joinSeq_left h]
      exact (apart i h 0 (by omega)).1
    · rw [joinSeq_right (by omega)]
      exact fun e => absurd (hg.inj (by omega) (by omega) e) (by omega)
  · by_cases h : i ≤ N
    · rw [joinSeq_left h, (apart i h 0 (by omega)).2]
      omega
    · rw [joinSeq_right (by omega), hg.adj_iff (by omega) (by omega)]
      omega

/- The vertex `v` lies outside `f 0, …, f N`, and it is adjacent to `f i` for `i ≤ N` exactly when
`i = n`. -/
def Berge.Internal.OnlyAt (G : SimpleGraph V) (f : ℕ → V) (N : ℕ) (n : ℕ) (v : V) : Prop :=
  ∀ i ≤ N, f i ≠ v ∧ (G.Adj (f i) v ↔ i = n)

/- The vertex `v` lies outside a path and is adjacent to none of its vertices. -/
def Berge.Internal.Clear (G : SimpleGraph V) (f : ℕ → V) (N : ℕ) (v : V) : Prop :=
  ∀ i ≤ N, f i ≠ v ∧ ¬G.Adj (f i) v

section Chains

variable {f : ℕ → V} {N : ℕ} {p q r s t : V}

/- In a Berge graph an induced path of positive length closed to a hole by two more vertices has
odd length. -/
theorem IsBerge.chain_two (hG : IsBerge G) (hf : InducedSeq G f N) (N1 : 1 ≤ N)
    (hp : OnlyAt G f N 0 p) (hq : OnlyAt G f N N q) (pq : G.Adj p q) : Odd N := by
  have g : InducedSeq G (seqCons p fun _ => q) 1 :=
    (inducedSeq_zero G q).precede fun i hi => ⟨pq.ne, iff_of_true pq (by omega)⟩
  have := hG.even_of_ends hf g le_rfl (by omega) fun i hi j hj => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact ⟨(hp i hi).1, (hp i hi).2.trans (by omega)⟩
    · exact ⟨(hq i hi).1, (hq i hi).2.trans (by omega)⟩
  rw [Nat.even_iff] at this
  rw [Nat.odd_iff]
  omega

/- In a Berge graph an induced path closed to a hole by three more vertices has even length. -/
theorem IsBerge.chain_three (hG : IsBerge G) (hf : InducedSeq G f N)
    (hp : OnlyAt G f N 0 p) (hq : Clear G f N q) (hr : OnlyAt G f N N r)
    (pq : G.Adj p q) (qr : G.Adj q r) (pr : Gᶜ.Adj p r) : Even N := by
  have g := inducedSeq_two pq qr pr.1 pr.2
  have := hG.even_of_ends hf g (by omega) (by omega) fun i hi j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact ⟨(hp i hi).1, (hp i hi).2.trans (by omega)⟩
    · exact ⟨(hq i hi).1, iff_of_false (hq i hi).2 (by omega)⟩
    · exact ⟨(hr i hi).1, (hr i hi).2.trans (by omega)⟩
  rw [Nat.even_iff] at this ⊢
  omega

/- In a Berge graph an induced path closed to a hole by four more vertices has odd length. -/
theorem IsBerge.chain_four (hG : IsBerge G) (hf : InducedSeq G f N)
    (hp : OnlyAt G f N 0 p) (hq : Clear G f N q) (hr : Clear G f N r) (hs : OnlyAt G f N N s)
    (pq : G.Adj p q) (qr : G.Adj q r) (rs : G.Adj r s) (pr : Gᶜ.Adj p r) (ps : Gᶜ.Adj p s)
    (qs : Gᶜ.Adj q s) : Odd N := by
  have g := inducedSeq_three pq qr rs pr.1 ps.1 qs.1 pr.2 ps.2 qs.2
  have := hG.even_of_ends hf g (by omega) (by omega) fun i hi j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact ⟨(hp i hi).1, (hp i hi).2.trans (by omega)⟩
    · exact ⟨(hq i hi).1, iff_of_false (hq i hi).2 (by omega)⟩
    · exact ⟨(hr i hi).1, iff_of_false (hr i hi).2 (by omega)⟩
    · exact ⟨(hs i hi).1, (hs i hi).2.trans (by omega)⟩
  rw [Nat.even_iff] at this
  rw [Nat.odd_iff]
  omega

/- In a Berge graph an induced path closed to a hole by five more vertices has even length. -/
theorem IsBerge.chain_five (hG : IsBerge G) (hf : InducedSeq G f N)
    (hp : OnlyAt G f N 0 p) (hq : Clear G f N q) (hr : Clear G f N r) (hs : Clear G f N s)
    (ht : OnlyAt G f N N t) (pq : G.Adj p q) (qr : G.Adj q r) (rs : G.Adj r s) (st : G.Adj s t)
    (pr : Gᶜ.Adj p r) (ps : Gᶜ.Adj p s) (pt : Gᶜ.Adj p t) (qs : Gᶜ.Adj q s) (qt : Gᶜ.Adj q t)
    (rt : Gᶜ.Adj r t) : Even N := by
  have tail := inducedSeq_three qr rs st qs.1 qt.1 rt.1 qs.2 qt.2 rt.2
  have g := tail.precede (v := p) (by
    rintro (_ | _ | _ | i) hi
    · exact ⟨pq.ne, iff_of_true pq rfl⟩
    · exact ⟨pr.1, iff_of_false pr.2 (by omega)⟩
    · exact ⟨ps.1, iff_of_false ps.2 (by omega)⟩
    · exact ⟨pt.1, iff_of_false pt.2 (by omega)⟩)
  have := hG.even_of_ends hf g (by omega) (by omega) fun i hi j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(hp i hi).1, (hp i hi).2.trans (by omega)⟩
    · exact ⟨(hq i hi).1, iff_of_false (hq i hi).2 (by omega)⟩
    · exact ⟨(hr i hi).1, iff_of_false (hr i hi).2 (by omega)⟩
    · exact ⟨(hs i hi).1, iff_of_false (hs i hi).2 (by omega)⟩
    · exact ⟨(ht i hi).1, (ht i hi).2.trans (by omega)⟩
  rw [Nat.even_iff] at this ⊢
  omega

end Chains

end SimpleGraph
