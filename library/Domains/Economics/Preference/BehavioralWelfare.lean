/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Finite.Basic

/-!
# Bernheim–Rangel behavioral welfare

For choice from generalized menus, assume each finite nonempty menu is available under some
condition and choices from available menus are nonempty subsets. The relation which rules out
choosing the second alternative whenever both are present has no directed cycle.
-/

namespace MathlibExt.Economics.Preference

private theorem path_menu {X : Type*} {R : X → X → Prop} {x y : X}
    (h : Relation.TransGen R x y) :
    ∃ A : Set X, A.Finite ∧ x ∈ A ∧ y ∈ A ∧ (∃ z ∈ A, R z y) ∧
      ∀ v ∈ A, v = x ∨ ∃ z ∈ A, R z v := by
  induction h with
  | @single y h =>
    refine ⟨{x, y}, Set.toFinite _, by simp, by simp, ⟨x, by simp, h⟩, ?_⟩
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact .inl rfl
    · rw [Set.mem_singleton_iff.mp hv]
      exact .inr ⟨x, by simp, h⟩
  | @tail u v _ h ih =>
    obtain ⟨A, hA, hx, hu, _, H⟩ := ih
    refine ⟨insert v A, hA.insert _, Set.mem_insert_of_mem _ hx, Set.mem_insert _ _,
      ⟨u, Set.mem_insert_of_mem _ hu, h⟩, ?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact .inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩
    rcases H w hw with r | ⟨z, hz, hzw⟩
    · exact .inl r
    · exact .inr ⟨z, Set.mem_insert_of_mem _ hz, hzw⟩

/-- **Bernheim–Rangel behavioral welfare relation.** Let $X$ be a set of alternatives, $D$ a
set of ancillary conditions, and $G$ a domain of pairs $(A,d)$ of a nonempty menu and a
condition. Suppose every finite nonempty menu occurs with some condition, and each domain pair
has a nonempty choice set $C(A,d)\subseteq A$. Define $xP^*y$ if no domain pair offering both
alternatives chooses $y$.

Then $P^*$ is acyclic, every choice is undominated in its menu, and every nonempty finite menu
has an undominated element. If choice throughout the domain selects exactly the greatest
elements for a single complete transitive relation $R$, then $xP^*y$ if and only if $xRy$ and
not $yRx$.

Source: B. D. Bernheim and A. Rangel, *Beyond Revealed Preference: Choice-Theoretic Foundations
for Behavioral Welfare Economics* (not read; unverified), Quarterly Journal of Economics 124
(2009), 51–104. -/
public theorem bernheimRangel {X D : Type*} (G : Set (Set X × D)) (C : Set X → D → Set X)
    (_hG : ∀ A d, (A, d) ∈ G → A.Nonempty)
    (full : ∀ A : Set X, A.Finite → A.Nonempty → ∃ d, (A, d) ∈ G)
    (choice : ∀ A d, (A, d) ∈ G → (C A d).Nonempty ∧ C A d ⊆ A) :
    let P := fun x y => ∀ A d, (A, d) ∈ G → x ∈ A → y ∈ A → y ∉ C A d
    (∀ x, ¬ Relation.TransGen P x x) ∧
    (∀ A d, (A, d) ∈ G → ∀ y ∈ C A d, ∀ x ∈ A, ¬ P x y) ∧
    (∀ A : Set X, A.Finite → A.Nonempty → ∃ y ∈ A, ∀ x ∈ A, ¬ P x y) ∧
    ∀ R : Preference X, (∀ A d, (A, d) ∈ G → C A d = R.choice A) →
      ∀ x y, P x y ↔ R.StrictPref x y := by
  intro P
  have safe (A : Set X) (d : D) (h : (A, d) ∈ G) (y : X) (hy : y ∈ C A d)
      (x : X) (hx : x ∈ A) (hp : P x y) : False := hp A d h hx ((choice A d h).2 hy) hy
  have exists_max (A : Set X) (hA : A.Finite) (hne : A.Nonempty) :
      ∃ y ∈ A, ∀ x ∈ A, ¬ P x y := by
    obtain ⟨d, hd⟩ := full A hA hne
    obtain ⟨⟨y, hy⟩, hsub⟩ := choice A d hd
    exact ⟨y, hsub hy, safe A d hd y hy⟩
  refine ⟨?_, safe, exists_max, ?_⟩
  · intro x path
    obtain ⟨A, hA, hx, _, pred, rest⟩ := path_menu path
    obtain ⟨y, hy, hmax⟩ := exists_max A hA ⟨x, hx⟩
    have : ∃ z ∈ A, P z y := (rest y hy).elim (fun eq => eq.symm ▸ pred) id
    obtain ⟨z, hz, hzy⟩ := this
    exact hmax z hz hzy
  · intro R hR x y
    constructor
    · intro h
      have no : ¬ R.R y x := by
        intro hyx
        obtain ⟨d, hd⟩ := full {x, y} (Set.toFinite _) ⟨x, by simp⟩
        apply h _ d hd (by simp) (by simp)
        rw [hR _ _ hd]
        refine ⟨by simp, fun z hz => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hyx
        · exact (R.complete _ _).elim id id
      exact ⟨(R.complete x y).resolve_right no, no⟩
    · intro h A d hd hx _ hy
      rw [hR _ _ hd] at hy
      exact h.2 (hy.2 x hx)

end MathlibExt.Economics.Preference
