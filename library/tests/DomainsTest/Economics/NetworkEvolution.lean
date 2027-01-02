/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.NetworkEvolution
import Mathlib.Tactic.Linarith

/-!
# Tests for improving paths and stochastic stability of networks

There are three members, and the payoff of each member is the number of links of the network.

* The change of a link is improving exactly if it adds the link, so the network with all links is
  the only pairwise stable network, and there is no closed cycle.
* The limit of the stationary distributions gives the network with all links the probability `1`.
-/

namespace DomainsTest.Economics.NetworkEvolution

open Domains.Economics.NetworkEvolution Finset Relation Filter Topology

def payoff (_ : Fin 3) (g : Finset (Link (Fin 3))) : ℝ := #g

theorem change_of_mem {g : Finset (Link (Fin 3))} {e : Link (Fin 3)} (he : e ∈ g) :
    #(change g e) < #g := by
  have h : change g e = g.erase e := by
    ext x
    simp only [change, mem_symmDiff, mem_singleton, mem_erase]
    by_cases hx : x = e <;> simp [hx, he]
  rw [h]
  exact card_erase_lt_of_mem he

theorem change_of_notMem {g : Finset (Link (Fin 3))} {e : Link (Fin 3)} (he : e ∉ g) :
    #g < #(change g e) := by
  have h : change g e = insert e g := by
    ext x
    simp only [change, mem_symmDiff, mem_singleton, mem_insert]
    by_cases hx : x = e <;> simp [hx, he]
  rw [h, card_insert_of_notMem he]
  exact Nat.lt_succ_self _

theorem isImproving_iff {g : Finset (Link (Fin 3))} {e : Link (Fin 3)} :
    IsImproving payoff g e ↔ e ∉ g := by
  constructor
  · rintro ⟨⟨i, -, h⟩, -⟩ he
    have h1 : (#g : ℝ) < #(change g e) := h
    exact (change_of_mem he).not_gt (by exact_mod_cast h1)
  · intro he
    have h : (#g : ℝ) < #(change g e) := by exact_mod_cast change_of_notMem he
    obtain ⟨⟨i, j⟩, hd⟩ := e
    exact ⟨⟨i, Sym2.mem_mk_left i j, h⟩, fun _ _ _ => h.le⟩

theorem card_lt_of_path {g h : Finset (Link (Fin 3))} (hgh : ReflTransGen (Step payoff) g h) :
    g = h ∨ #g < #h := by
  induction hgh with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    obtain ⟨e, rfl, he⟩ := hbc
    have h1 := change_of_notMem (isImproving_iff.1 he)
    rcases ih with rfl | ih
    · exact Or.inr h1
    · exact Or.inr (ih.trans h1)

theorem not_isClosedCycle (C : Finset (Finset (Link (Fin 3)))) : ¬ IsClosedCycle payoff C := by
  rintro ⟨h1, h2, -⟩
  obtain ⟨g, hg, h, hh, hne⟩ := one_lt_card.1 h1
  rcases card_lt_of_path (h2 g hg h hh) with h3 | h3
  · exact hne h3
  · rcases card_lt_of_path (h2 h hh g hg) with h4 | h4
    · exact hne h4.symm
    · exact h3.not_gt h4

theorem eq_univ_of_isPairwiseStable {g : Finset (Link (Fin 3))}
    (h : IsPairwiseStable payoff g) : g = univ := by
  refine eq_univ_iff_forall.2 fun e => ?_
  by_contra he
  have h1 : (#g : ℝ) < #(change g e) := by exact_mod_cast change_of_notMem he
  obtain ⟨⟨i, j⟩, hd⟩ := e
  exact (h.2 _ he i j rfl h1).not_gt h1

example (g : Finset (Link (Fin 3))) : ReflTransGen (Step payoff) g univ := by
  obtain ⟨h, h1, h2 | ⟨C, hC, -⟩⟩ := (exists_path_and_stochasticStability payoff).1 g
  · rwa [eq_univ_of_isPairwiseStable h2] at h1
  · exact absurd hC (not_isClosedCycle C)

example (q : Link (Fin 3) → ℝ) (hq : ∀ e, 0 < q e) (hq1 : ∑ e, q e = 1) :
    ∃ μ : ℝ → Finset (Link (Fin 3)) → ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsStationary (transition payoff q ε) (μ ε)) ∧
        Tendsto (fun ε => μ ε univ) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨μ, h1, μ₀, h2, h3, h4, -, h5⟩ :=
    (exists_path_and_stochasticStability payoff).2 q hq hq1
  refine ⟨μ, fun ε hε => (h1 ε hε _).2 rfl, ?_⟩
  have h6 : μ₀ univ = 1 := by
    rw [← h4, sum_eq_single univ (fun g _ hg => ?_) fun h => absurd (mem_univ _) h]
    by_contra h7
    rcases h5 g ((h3 g).lt_of_ne' h7) with h8 | ⟨C, hC, -⟩
    · exact hg (eq_univ_of_isPairwiseStable h8)
    · exact not_isClosedCycle C hC
  exact h6 ▸ h2 univ

end DomainsTest.Economics.NetworkEvolution
