/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Kappa
import MathlibExt.GroupTheory.Kourovka13Problem12.BlowUp
import MathlibExt.GroupTheory.Kourovka13Problem12.VertexHyperbolic

/-!
# Accessibility of hyperbolic groups over finite subgroups

Accessibility over finite subgroups is due to P. A. Linnell, *On accessibility of groups*, J. Pure
Appl. Algebra 30 (1983), for finitely generated groups and finite subgroups of bounded order, and to
M. J. Dunwoody, *The accessibility of finitely presented groups*, Invent. Math. 81 (1985), for
finitely presented groups.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction SimpleGraph CerednikDrinfeld.Mumford

universe u

/- Vertex stabilizers of a cocompact tree with finite edge stabilizers for a word-hyperbolic group
are word-hyperbolic. -/
private theorem FiniteTree.hyperbolic {G : Type u} [Group G] (hG : Group.IsHyperbolic G)
    (K : FiniteTree G)
    (x : K.X) : Group.IsHyperbolic (stabilizer G x) :=
  hyperbolic_vertex_stabilizer hG K.tree (fun s t h => by
    have := K.finite_edge ⟨(s, t), h⟩
    rw [stabilizer_dart] at this
    have : Finite (stabilizer G s ⊓ stabilizer G t : Subgroup G) := this
    infer_instance) x

/- Accessibility: a word-hyperbolic group acts without inversions and with finitely many orbits of
vertices and edges on a simplicial tree with finite edge stabilizers, such that no vertex stabilizer
splits over a finite group. The vertex stabilizers are word-hyperbolic and finitely generated. -/
theorem exists_terminal_tree {G : Type u} [Group G] (hG : Group.IsHyperbolic G) :
    ∃ K : FiniteTree G, ∀ x : K.X, ¬ SplitsOverFinite (stabilizer G x) ∧
      Group.IsHyperbolic (stabilizer G x) ∧ Group.FG (stabilizer G x) := by
  suffices H : ∀ (n : ℕ) (G : Type u) [Group G], Group.IsHyperbolic G → splitComplexity G = n →
      ∃ K : FiniteTree G, ∀ x : K.X, ¬ SplitsOverFinite (stabilizer G x) by
    obtain ⟨K, hK⟩ := H _ G hG rfl
    exact ⟨K, fun x => ⟨hK x, K.hyperbolic hG x, (K.hyperbolic hG x).fg⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hG hn
    by_cases h : SplitsOverFinite G
    · obtain ⟨X, _, T, _, hT, h₁, h₂, h₃⟩ := h
      have : Group.FG G := hG.fg
      obtain ⟨x⟩ := hT.connected.nonempty
      obtain ⟨L, f, hf, hfm, -⟩ := exists_finiteTree hT h₂ h₃ x
      have hst (y : L.X) : stabilizer G (f y) = stabilizer G y := by
        ext g
        rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hfm, hf.eq_iff]
      have hex (ω : orbitRel.Quotient G L.X) : ∃ N : FiniteTree (stabilizer G ω.out),
          ∀ y : N.X, ¬ SplitsOverFinite (stabilizer (stabilizer G ω.out) y) := by
        refine ih _ ?_ _ (L.hyperbolic hG _) rfl
        rw [← hn, ← hst]
        exact splitComplexity_lt hG hT h₁ h₂ h₃ _
      choose N hN using hex
      obtain ⟨T', -, -, -, -, -, hs, -⟩ := L.exists_blowup N
      refine ⟨T', fun z hz => ?_⟩
      obtain ⟨ω, y, ⟨e⟩⟩ := hs z
      exact hN ω y (hz.congr e)
    · refine ⟨.point G, fun x hx => h (hx.congr ?_)⟩
      have ht : stabilizer G x = ⊤ := by
        ext g
        exact ⟨fun _ => Subgroup.mem_top g, fun _ => rfl⟩
      exact (MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
