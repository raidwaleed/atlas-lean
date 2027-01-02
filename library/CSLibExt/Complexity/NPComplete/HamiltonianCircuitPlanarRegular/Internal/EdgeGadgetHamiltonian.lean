/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.EdgeGadget
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.TwoFactor
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Hamiltonian cycles of a graph with gadgets

Suppose that every gadget of `addGadgets` can be traversed by a path from the first end of its edge
to the second one. Then the graph with the gadgets is Hamiltonian if and only if the graph without
them has a Hamiltonian cycle through all the edges that carry a gadget
(`isHamiltonian_addGadgets_iff`).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal

open SimpleGraph

variable {V E W : Type*} {K : SimpleGraph V} {s t : E → V} {D : E → Gadget}

/- A connected graph has an edge that leaves any set which contains some but not all vertices. -/
private theorem exists_leave {H : SimpleGraph W} (hH : H.Connected) {S : Set W} {x y : W}
    (hx : x ∈ S) (hy : y ∉ S) : ∃ a ∈ S, ∃ b ∉ S, H.Adj a b := by
  obtain ⟨p⟩ := hH.preconnected x y
  obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart S hx hy
  exact ⟨_, h₁, _, h₂, d.adj⟩

/- In a graph whose vertices have two neighbours each, the number of edges that leave a set of
vertices is even. -/
private theorem even_sum_ncard_sdiff [Finite W] {H : SimpleGraph W}
    (h2 : ∀ v, (H.neighborSet v).ncard = 2) (I : Finset W) :
    Even (∑ v ∈ I, (H.neighborSet v \ I).ncard) := by
  classical
  have := Fintype.ofFinite W
  have e₁ : ∑ v ∈ I, (H.neighborSet v ∩ I).ncard = 2 * (H.induce (I : Set W)).edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext w
    simp [and_comm]
  have e₂ : ∑ v ∈ I, ((H.neighborSet v ∩ I).ncard + (H.neighborSet v \ I).ncard) = 2 * I.card := by
    rw [Finset.sum_congr rfl fun v _ => (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _).trans (h2 v)]
    simp [mul_comm]
  rw [Finset.sum_add_distrib, e₁] at e₂
  exact ⟨I.card - (H.induce (I : Set W)).edgeFinset.card, by omega⟩

/- The vertices `u` and `v` are the two ends of `e`. -/
private def Ends (s t : E → V) (e : E) (u v : V) : Prop := u = s e ∧ v = t e ∨ u = t e ∧ v = s e

private theorem Ends.eq {e : E} {u v : V} (h : Ends s t e u v) : s(u, v) = s(s e, t e) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, Sym2.eq_swap]

private theorem Ends.symm {e : E} {u v : V} (h : Ends s t e u v) : Ends s t e v u :=
  h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩

/- Suppose that a graph on `V` arises from a graph with gadgets by turning every gadget into an
edge. If each end of a gadget has exactly one neighbour in it, then the vertices of `V` keep their
numbers of neighbours. -/
private theorem ncard_neighborSet_contract
    (hinj : Function.Injective fun e => s(s e, t e))
    (hne : ∀ e, s e ≠ t e) {H' : SimpleGraph (V ⊕ Σ e, Fin (D e).size)} {H : SimpleGraph V}
    (hb : ∀ u v, H.Adj u v ↔ H'.Adj (.inl u) (.inl v) ∨ ∃ e, Ends s t e u v)
    (hd : ∀ e, ¬H'.Adj (.inl (s e)) (.inl (t e)))
    (hl : ∀ u e i, H'.Adj (.inl u) (.inr ⟨e, i⟩) → u = s e ∨ u = t e)
    (hs : ∀ e, ∃! i, H'.Adj (.inl (s e)) (.inr ⟨e, i⟩))
    (ht : ∀ e, ∃! i, H'.Adj (.inl (t e)) (.inr ⟨e, i⟩)) (v : V) :
    (H'.neighborSet (.inl v)).ncard = (H.neighborSet v).ncard := by
  classical
  have hd' e : ¬H'.Adj (.inl (t e)) (.inl (s e)) := fun h => hd e h.symm
  -- the other end of a gadget
  let φ : V ⊕ (Σ e, Fin (D e).size) → V :=
    Sum.elim id fun x => if v = s x.1 then t x.1 else s x.1
  have hφ {e i} (h : H'.Adj (.inl v) (.inr ⟨e, i⟩)) : Ends s t e v (φ (.inr ⟨e, i⟩)) := by
    by_cases hv : v = s e
    · exact .inl ⟨hv, ite_eq_left hv⟩
    · exact .inr ⟨(hl _ _ _ h).resolve_left hv, ite_eq_right hv⟩
  have hno {e w} (h : Ends s t e v w) : ¬H'.Adj (.inl v) (.inl w) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hd e, hd' e]
  have hinj' : Set.InjOn φ (H'.neighborSet (.inl v)) := by
    rintro (a | ⟨e, i⟩) ha (b | ⟨e', j⟩) hb' hab
    · exact congrArg _ hab
    · exact (hno (hφ hb') (by rwa [← hab])).elim
    · exact (hno (hφ ha) (by rwa [hab])).elim
    · have h₁ := hφ ha
      have h₂ := hφ hb'
      rw [← hab] at h₂
      obtain rfl : e' = e := hinj (h₂.eq.symm.trans h₁.eq)
      rcases hl _ _ _ ha with rfl | rfl
      · rw [(hs e').unique ha hb']
      · rw [(ht e').unique ha hb']
  rw [← hinj'.ncard_image]
  congr 1
  ext w
  simp only [Set.mem_image, mem_neighborSet, hb]
  constructor
  · rintro ⟨a | ⟨e, i⟩, ha, rfl⟩
    exacts [.inl ha, .inr ⟨e, hφ ha⟩]
  · rintro (h | ⟨e, he⟩)
    · exact ⟨.inl w, h, rfl⟩
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨i, hi, -⟩ := hs e
        exact ⟨.inr ⟨e, i⟩, hi, ite_eq_left rfl⟩
      · obtain ⟨i, hi, -⟩ := ht e
        exact ⟨.inr ⟨e, i⟩, hi, ite_eq_right (hne e).symm⟩

/- A connected two-factor passes through every gadget exactly once, from one end to the other. -/
private theorem existsUnique_link [Finite V] [Finite E] {H' : SimpleGraph (V ⊕ Σ e, Fin (D e).size)}
    (hle : H' ≤ addGadgets K s t D) (hc : H'.Connected)
    (h2 : ∀ x, (H'.neighborSet x).ncard = 2) (hV : ∀ a b : V, ∃ c, c ≠ a ∧ c ≠ b)
    (hne : ∀ e, s e ≠ t e) (hsize : ∀ e, 0 < (D e).size) (e : E) :
    (∃! i, H'.Adj (.inl (s e)) (.inr ⟨e, i⟩)) ∧ (∃! i, H'.Adj (.inl (t e)) (.inr ⟨e, i⟩)) ∧
      ¬H'.Adj (.inl (s e)) (.inl (t e)) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  let ι : Fin (D e).size ↪ V ⊕ (Σ e, Fin (D e).size) :=
    ⟨fun i => .inr ⟨e, i⟩, fun i j h => by simpa using h⟩
  let I := Finset.univ.map ι
  have hI {x} : x ∈ I ↔ ∃ i, x = .inr ⟨e, i⟩ := by
    simp only [I, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  -- the vertices of the gadget that are linked to `u`
  let A u := Finset.univ.filter fun i => H'.Adj (.inl u) (.inr ⟨e, i⟩)
  have hA {u i} : i ∈ A u ↔ H'.Adj (.inl u) (.inr ⟨e, i⟩) := by simp [A]
  have hAN u : ((A u).map ι : Set _) ⊆ H'.neighborSet (.inl u) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    exact hA.mp hi
  have hA2 u : (A u).card ≤ 2 := by
    rw [← h2 (.inl u), ← Finset.card_map ι, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (hAN u)
  -- all neighbours of `u` lie in the gadget, or all but the vertex `w`
  have hAeq u (h : (A u).card = 2) {x} (hx : H'.Adj (.inl u) x) : x ∈ I := by
    have := Set.eq_of_subset_of_ncard_le (hAN u)
      (by rw [h2, Set.ncard_coe_finset, Finset.card_map, h])
    have hx : x ∈ H'.neighborSet (.inl u) := hx
    rw [← this] at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    exact hI.mpr ⟨i, rfl⟩
  have hA1 u w (h : (A u).card = 1) (hw : H'.Adj (.inl u) (.inl w)) {x} (hx : H'.Adj (.inl u) x) :
      x ∈ I ∨ x = .inl w := by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    have hi' := hA.mp (hi ▸ Finset.mem_singleton_self i)
    have : ({.inr ⟨e, i⟩, .inl w} : Set (V ⊕ Σ e, Fin (D e).size)) = H'.neighborSet (.inl u) := by
      refine Set.eq_of_subset_of_ncard_le ?_ (by rw [h2, Set.ncard_pair (by simp)])
      rintro _ (rfl | rfl)
      exacts [hi', hw]
    have hx : x ∈ H'.neighborSet (.inl u) := hx
    rw [← this] at hx
    exact hx.imp (fun h => hI.mpr ⟨i, h⟩) id
  -- the gadget is left only through its ends
  have hleave {i x} (h : H'.Adj (.inr ⟨e, i⟩) x) :
      x ∈ I ∨ x = .inl (s e) ∧ i ∈ A (s e) ∨ x = .inl (t e) ∧ i ∈ A (t e) := by
    have h' := hle h
    cases h' with
    | left' hu _ => subst hu; exact .inr (.inl ⟨rfl, hA.mpr h.symm⟩)
    | right' hu _ => subst hu; exact .inr (.inr ⟨rfl, hA.mpr h.symm⟩)
    | inner _ _ => exact .inl (hI.mpr ⟨_, rfl⟩)
  have heven : Even ((A (s e)).card + (A (t e)).card) := by
    have h := even_sum_ncard_sdiff h2 I
    rw [Finset.sum_map] at h
    convert h using 1
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hset : H'.neighborSet (ι i) \ I = {x | x = .inl (s e) ∧ i ∈ A (s e)} ∪
        {x | x = .inl (t e) ∧ i ∈ A (t e)} := by
      ext x
      constructor
      · rintro ⟨h, hx⟩
        exact (hleave h).resolve_left hx
      · have hn u : .inl u ∉ (I : Set (V ⊕ Σ e, Fin (D e).size)) := by simp [hI]
        rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        exacts [⟨(hA.mp h).symm, hn _⟩, ⟨(hA.mp h).symm, hn _⟩]
    have hst : (.inl (s e) : V ⊕ Σ e, Fin (D e).size) ≠ .inl (t e) := by simp [hne e]
    rw [hset, ← hA (u := s e), ← hA (u := t e)]
    by_cases h₁ : i ∈ A (s e) <;> by_cases h₂ : i ∈ A (t e) <;>
      simp [h₁, h₂, Set.ncard_pair hst.symm]
  let z : Fin (D e).size := ⟨0, hsize e⟩
  have hz : ι z ∈ I := hI.mpr ⟨z, rfl⟩
  have hs2 := hA2 (s e)
  have ht2 := hA2 (t e)
  -- a set that contains the gadget is left somewhere
  have leave (S : Set (V ⊕ Σ e, Fin (D e).size)) (hS : ∀ x ∈ I, x ∈ S) {v : V} (hv : .inl v ∉ S)
      (hSV : ∀ u, .inl u ∈ S → u = s e ∨ u = t e)
      (hg : ∀ x, .inl x ∉ S → (x = s e → A (s e) = ∅) ∧ (x = t e → A (t e) = ∅))
      (hsS : .inl (s e) ∈ S → ∀ x, H'.Adj (.inl (s e)) x → x ∈ S)
      (htS : .inl (t e) ∈ S → ∀ x, H'.Adj (.inl (t e)) x → x ∈ S)
      (hin : ∀ x ∈ S, x ∈ I ∨ ∃ u, x = .inl u) : False := by
    obtain ⟨a, ha, b, hb, hab⟩ := exists_leave hc (hS _ hz) hv
    rcases hin a ha with h | ⟨u, rfl⟩
    · obtain ⟨i, rfl⟩ := hI.mp h
      rcases hleave hab with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hb (hS _ h)
      · simp [(hg _ hb).1 rfl] at h
      · simp [(hg _ hb).2 rfl] at h
    · rcases hSV u ha with rfl | rfl
      exacts [hb (hsS ha _ hab), hb (htS ha _ hab)]
  have both : ¬((∀ x, H'.Adj (.inl (s e)) x → x ∈ I ∨ x = .inl (t e)) ∧
      ∀ x, H'.Adj (.inl (t e)) x → x ∈ I ∨ x = .inl (s e)) := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨c, hcs, hct⟩ := hV (s e) (t e)
    refine leave {x | x ∈ I ∨ x = .inl (s e) ∨ x = .inl (t e)} (fun x => .inl) (v := c)
      (by simp [hI, hcs, hct]) (fun u hu => by simpa [hI] using hu) (fun x hx => ?_)
      (fun _ x hx => (h₁ x hx).imp id .inr) (fun _ x hx => (h₂ x hx).imp id .inl) fun x hx =>
        hx.imp id (·.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩)
    simp only [Set.mem_ofPred_eq, not_or] at hx
    exact ⟨fun h => (hx.2.1 (h ▸ rfl)).elim, fun h => (hx.2.2 (h ▸ rfl)).elim⟩
  have key : (A (s e)).card = 1 ∧ (A (t e)).card = 1 := by
    by_contra hcon
    have hcases : (A (s e)).card = 0 ∧ (A (t e)).card = 0 ∨
        (A (s e)).card = 2 ∧ (A (t e)).card = 0 ∨
        (A (s e)).card = 0 ∧ (A (t e)).card = 2 ∨ (A (s e)).card = 2 ∧ (A (t e)).card = 2 := by
      obtain ⟨m, hm⟩ := heven
      omega
    rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [Finset.card_eq_zero] at h₁ h₂
      exact leave I (fun x => id) (v := s e) (by simp [hI]) (by simp [hI])
        (fun _ _ => ⟨fun _ => h₁, fun _ => h₂⟩) (by simp [hI]) (by simp [hI]) fun x => .inl
    · rw [Finset.card_eq_zero] at h₂
      refine leave {x | x ∈ I ∨ x = .inl (s e)} (fun x => .inl) (v := t e)
        (by simp [hI, (hne e).symm]) (fun u hu => .inl (by simpa [hI] using hu)) (fun x hx => ?_)
        (fun _ x hx => .inl (hAeq _ h₁ hx)) (fun h => ?_) fun x hx => hx.imp id fun h => ⟨_, h⟩
      · simp only [Set.mem_ofPred_eq, not_or] at hx
        exact ⟨fun h => (hx.2 (h ▸ rfl)).elim, fun _ => h₂⟩
      · simp [hI, (hne e).symm] at h
    · rw [Finset.card_eq_zero] at h₁
      refine leave {x | x ∈ I ∨ x = .inl (t e)} (fun x => .inl) (v := s e)
        (by simp [hI, hne e]) (fun u hu => .inr (by simpa [hI] using hu)) (fun x hx => ?_)
        (fun h => ?_) (fun _ x hx => .inl (hAeq _ h₂ hx)) fun x hx => hx.imp id fun h => ⟨_, h⟩
      · simp only [Set.mem_ofPred_eq, not_or] at hx
        exact ⟨fun _ => h₁, fun h => (hx.2 (h ▸ rfl)).elim⟩
      · simp [hI, hne e] at h
    · exact both ⟨fun x hx => .inl (hAeq _ h₁ hx), fun x hx => .inl (hAeq _ h₂ hx)⟩
  have uniq {u} (h : (A u).card = 1) : ∃! i, H'.Adj (.inl u) (.inr ⟨e, i⟩) := by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    exact ⟨i, hA.mp (by simp [hi]), fun j hj => by simpa [hi] using hA.mpr hj⟩
  exact ⟨uniq key.1, uniq key.2, fun h => both ⟨fun x => hA1 _ _ key.1 h, fun x =>
    hA1 _ _ key.2 h.symm⟩⟩

/- More edges in `K` and in the gadgets give more edges. -/
private theorem GadgetAdj.mono {K' : SimpleGraph V} {a : E → ℕ → ℕ → Prop} {l r : E → ℕ → Prop}
    {x y : V ⊕ Σ e, Fin (D e).size} (h : GadgetAdj K' s t D x y)
    (hK : ∀ u v, K'.Adj u v → K.Adj u v)
    (ha : ∀ e i j, j < (D e).size → (D e).adj i j → a e i j) (hl : ∀ e i, (D e).left i → l e i)
    (hr : ∀ e i, (D e).right i → r e i) :
    GadgetAdj K s t (fun e => ⟨(D e).size, a e, l e, r e⟩) x y := by
  cases h with
  | base h => exact .base (hK _ _ h)
  | left hu h => exact .left hu (hl _ _ h)
  | left' hu h => exact .left' hu (hl _ _ h)
  | right hu h => exact .right hu (hr _ _ h)
  | right' hu h => exact .right' hu (hr _ _ h)
  | @inner e i j hij h => exact .inner hij (h.imp (ha _ _ _ j.2) (ha _ _ _ i.2))

/- A path with `n` vertices, whose first and last vertices are joined to the two ends. -/
private def pathGadget (n : ℕ) : Gadget where
  size := n
  adj i j := i + 1 = j
  left i := i = 0
  right i := i + 1 = n

/- The part of `H` outside the gadgets. -/
private def outside (H : SimpleGraph V) (s t : E → V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ∀ e, ¬Ends s t e u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e he => h.2 e he.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/- A connected two-factor that contains the pairs `s e`, `t e` stays one when a path is placed on
each of them. -/
private theorem connected_two_factor_paths {n : E → ℕ} {H : SimpleGraph V} (hc : H.Connected)
    (hinj : Function.Injective fun e => s(s e, t e))
    (hne : ∀ e, s e ≠ t e) (hsize : ∀ e, 0 < n e) (h2 : ∀ v, (H.neighborSet v).ncard = 2)
    (hst : ∀ e, H.Adj (s e) (t e)) :
    let H' := addGadgets (outside H s t) s t fun e => pathGadget (n e)
    H'.Connected ∧ ∀ x, (H'.neighborSet x).ncard = 2 := by
  classical
  intro H'
  have hadj {x y} : H'.Adj x y ↔ GadgetAdj (outside H s t) s t (fun e => pathGadget (n e)) x y :=
    Iff.rfl
  constructor
  · -- every vertex is reached from the first end of its gadget
    have hin e : ∀ i (hi : i < n e), H'.Reachable (.inl (s e)) (.inr ⟨e, ⟨i, hi⟩⟩) := by
      intro i
      induction i with
      | zero => exact fun _ => Adj.reachable (.left rfl rfl)
      | succ i ih =>
        intro hi
        exact (ih (by omega)).trans (Adj.reachable (.inner (fun h => by
            have := congrArg Fin.val h
            dsimp only at this
            omega) (.inl rfl)))
    have hstep {u v} (h : H.Adj u v) : H'.Reachable (.inl u) (.inl v) := by
      have he e : H'.Reachable (.inl (s e)) (.inl (t e)) := by
        have := hsize e
        exact (hin e (n e - 1) (by omega)).trans
          (Adj.reachable (.right' rfl (show n e - 1 + 1 = n e by omega)))
      by_cases hg : ∃ e, Ends s t e u v
      · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hg
        exacts [he e, (he e).symm]
      · push Not at hg
        exact Adj.reachable (.base ⟨h, hg⟩)
    have hbase {u v} (p : H.Walk u v) : H'.Reachable (.inl u) (.inl v) := by
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hstep h).trans ih
    obtain ⟨o⟩ := hc.nonempty
    have hall : ∀ x, H'.Reachable (.inl o) x := by
      rintro (v | ⟨e, i⟩)
      · exact (hc.preconnected o v).elim hbase
      · exact ((hc.preconnected o (s e)).elim hbase).trans (hin e i i.2)
    have : Nonempty (V ⊕ Σ e, Fin (pathGadget (n e)).size) := ⟨.inl o⟩
    exact ⟨fun x y => (hall x).symm.trans (hall y)⟩
  · rintro (v | ⟨e, i⟩)
    · rw [← h2 v]
      refine ncard_neighborSet_contract hinj hne (fun u v => ?_) (fun e h => ?_)
        (fun u e i h => ?_) (fun e => ⟨⟨0, hsize e⟩, hadj.mpr (.left rfl rfl), fun i h => ?_⟩)
        (fun e => ⟨⟨n e - 1, show n e - 1 < n e by have := hsize e; omega⟩,
          hadj.mpr (.right rfl (show n e - 1 + 1 = n e by have := hsize e; omega)),
          fun i h => ?_⟩) v
      · constructor
        · intro h
          by_cases hg : ∃ e, Ends s t e u v
          · exact .inr hg
          · push Not at hg
            exact .inl (.base ⟨h, hg⟩)
        · rintro (h | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · replace h := hadj.mp h
            cases h with | base h => exact h.1
          · exact hst e
          · exact (hst e).symm
      · replace h := hadj.mp h
        cases h with | base h => exact h.2 e (.inl ⟨rfl, rfl⟩)
      · replace h := hadj.mp h
        cases h with
        | left hu _ => exact .inl hu
        | right hu _ => exact .inr hu
      · replace h := hadj.mp h
        cases h with
        | left _ h => exact Fin.ext h
        | right h _ => exact (hne e h).elim
      · replace h := hadj.mp h
        cases h with
        | left h _ => exact (hne e h.symm).elim
        | right _ h => exact Fin.ext (by have : i.1 + 1 = n e := h; dsimp only; omega)
    · -- the vertex before and the vertex after
      let a : V ⊕ Σ e, Fin (pathGadget (n e)).size :=
        if h : i.1 = 0 then .inl (s e) else .inr ⟨e, ⟨i - 1, by omega⟩⟩
      let b : V ⊕ Σ e, Fin (pathGadget (n e)).size :=
        if h : i.1 + 1 = n e then .inl (t e) else .inr ⟨e, ⟨i + 1, show i.1 + 1 < n e by
          have : i.1 < n e := i.2
          omega⟩⟩
      refine Set.ncard_eq_two.mpr ⟨a, b, ?_, ?_⟩
      · dsimp only [a, b]
        split_ifs <;> simp [hne e]
        exact fun h => by
          have := congrArg Fin.val h
          dsimp only at this
          omega
      · ext x
        simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro h
          replace h := hadj.mp h
          cases h with
          | left' hu h => exact .inl (by simp only [a, dite_eq_left (show i.1 = 0 from h), hu])
          | right' hu h =>
            exact .inr (by simp only [b, dite_eq_left (show i.1 + 1 = n e from h), hu])
          | @inner _ _ j _ h =>
            have hj : j.1 < n e := j.2
            rcases h with h | h
            · have h : i.1 + 1 = j.1 := h
              refine .inr ?_
              simp only [b, dite_eq_right (show ¬i.1 + 1 = n e by omega)]
              congr
              exact Fin.ext h.symm
            · have h : j.1 + 1 = i.1 := h
              refine .inl ?_
              simp only [a, dite_eq_right (show ¬i.1 = 0 by omega)]
              congr
              exact Fin.ext (show j.1 = i.1 - 1 by omega)
        · rintro (rfl | rfl)
          · dsimp only [a]
            split_ifs with h
            · exact .left' rfl h
            · exact .inner (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                (.inr (show i.1 - 1 + 1 = i.1 by omega))
          · dsimp only [b]
            split_ifs with h
            · exact .right' rfl h
            · exact .inner (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                (.inl rfl)

/- In every gadget the vertices `0, 1, …` form a path in this order. The first of them is joined to
the first end and the last of them to the second end. The graph with the gadgets is Hamiltonian if
and only if some connected graph `H` on the old vertices, in which every vertex has exactly two
neighbours, contains all the pairs `s e`, `t e` and otherwise only edges of `K`. Such an `H` is a
Hamiltonian cycle through all these pairs. -/
theorem isHamiltonian_addGadgets_iff [Fintype V] [Fintype (V ⊕ Σ e, Fin (D e).size)]
    [DecidableEq (V ⊕ Σ e, Fin (D e).size)] (hV : 3 ≤ Fintype.card V)
    (hinj : Function.Injective fun e => s(s e, t e))
    (hne : ∀ e, s e ≠ t e) (hsize : ∀ e, 0 < (D e).size)
    (hpath : ∀ e i, i + 1 < (D e).size → (D e).adj i (i + 1)) (hleft : ∀ e, (D e).left 0)
    (hright : ∀ e, (D e).right ((D e).size - 1)) :
    (addGadgets K s t D).IsHamiltonian ↔ ∃ H : SimpleGraph V, H.Connected ∧
      (∀ v, (H.neighborSet v).ncard = 2) ∧ (∀ e, H.Adj (s e) (t e)) ∧
      ∀ u v, H.Adj u v → K.Adj u v ∨ ∃ e, u = s e ∧ v = t e ∨ u = t e ∧ v = s e := by
  classical
  have : Finite E := Finite.of_injective
    (fun e => (.inr ⟨e, ⟨0, hsize e⟩⟩ : V ⊕ Σ e, Fin (D e).size)) fun e e' h =>
      congrArg Sigma.fst (Sum.inr_injective h)
  rw [isHamiltonian_iff_exists_two_factor
    (hV.trans (Fintype.card_le_of_injective _ Sum.inl_injective))]
  constructor
  · rintro ⟨H', hle, hc, h2⟩
    have hV' (a b : V) : ∃ c, c ≠ a ∧ c ≠ b := by
      obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b})
        (t := Finset.univ) (Finset.card_le_two.trans_lt hV)
      exact ⟨c, by simpa using hc⟩
    have link := existsUnique_link hle hc h2 hV' hne hsize
    let H : SimpleGraph V :=
      { Adj u v := H'.Adj (.inl u) (.inl v) ∨ ∃ e, Ends s t e u v
        symm := ⟨fun _ _ h => h.imp (·.symm) fun ⟨e, h⟩ => ⟨e, h.symm⟩⟩
        loopless := ⟨fun v h => h.elim (fun h => h.ne rfl) fun ⟨e, h⟩ =>
          h.elim (fun h => hne e (h.1.symm.trans h.2)) fun h => hne e (h.2.symm.trans h.1)⟩ }
    refine ⟨H, ?_, fun v => ?_, fun e => .inr ⟨e, .inl ⟨rfl, rfl⟩⟩,
      fun u v h => h.imp (fun h => ?_) id⟩
    · -- the vertices of a gadget go to its first end
      let ψ : V ⊕ (Σ e, Fin (D e).size) → V := Sum.elim id fun x => s x.1
      have hψ {x y} (h : H'.Adj x y) : H.Reachable (ψ x) (ψ y) := by
        have hst e : H.Reachable (s e) (t e) := Adj.reachable (.inr ⟨e, .inl ⟨rfl, rfl⟩⟩)
        cases hle h with
        | base _ => exact Adj.reachable (.inl h)
        | left hu _ => subst hu; rfl
        | left' hu _ => subst hu; rfl
        | right hu _ => subst hu; exact (hst _).symm
        | right' hu _ => subst hu; exact hst _
        | inner _ _ => rfl
      have hψ' {x y} (p : H'.Walk x y) : H.Reachable (ψ x) (ψ y) := by
        induction p with
        | nil => rfl
        | cons h _ ih => exact (hψ h).trans ih
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      exact ⟨fun u v => (hc.preconnected (.inl u) (.inl v)).elim hψ'⟩
    · rw [← h2 (.inl v)]
      refine (ncard_neighborSet_contract hinj hne (fun _ _ => Iff.rfl) (fun e => (link e).2.2)
        (fun u e i h => ?_) (fun e => (link e).1) (fun e => (link e).2.1) v).symm
      cases hle h with
      | left hu _ => exact .inl hu
      | right hu _ => exact .inr hu
    · cases hle h with
      | base h => exact h
  · rintro ⟨H, hc, h2, hst, hK⟩
    have hR {e i} (h : i + 1 = (D e).size) : (D e).right i := by
      have := hright e
      rwa [← h] at this
    refine ⟨addGadgets (outside H s t) s t fun e => pathGadget (D e).size, ?_,
      connected_two_factor_paths hc hinj hne hsize h2 hst⟩
    exact fun x y h => GadgetAdj.mono (K' := outside H s t) (D := fun e => pathGadget (D e).size)
      (a := fun e => (D e).adj) (l := fun e => (D e).left) (r := fun e => (D e).right) h
      (fun u v h => (hK u v h.1).resolve_right fun ⟨e, he⟩ =>
      h.2 e he) (fun e i j hj h => (show i + 1 = j from h) ▸ hpath e i (h.trans_lt hj))
      (fun e i h => (show i = 0 from h) ▸ hleft e) fun e i h => hR h

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal
