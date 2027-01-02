/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
import MathlibExt.Data.Multiset.SumEncoding
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# Centred GIN sum encodings of bounded multisets

This file states the centred sum-based injective encodings behind Lemma 5 and
Corollary 6 of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural
Networks?*, ICLR 2019. The GIN update `(c, M) ↦ (1 + ε) * f c + (M.map f).sum`
adds the `(1 + ε)` self-weight with `ε` irrational, in scalar and vector form;
every pair function `g` factors through the update there. The uncentred
rational digit backbone is in `MathlibExt.Data.Multiset.SumEncoding`. If `C`
is countable then the exact 1-WL colours `WLColor C k` are countable at every
round `k`.

## Main results

- `countable_wlColor`: if `C` is countable then `WLColor C k` is countable at
  every round `k`.
- `exists_gin_sum_universal_bounded_multiset`: if `X` is countable then some
  `f : X → ℝ` makes `(c, M) ↦ (1 + ε) * f c + (M.map f).sum` injective on
  `{p | p.2.card < N}` for every irrational `ε`, and every `g` into a nonempty
  `β` factors through that GIN update there.
- `exists_gin_vec_sum_universal_bounded_multiset`: if `X` is countable and
  `n ≠ 0` then some `f : X → Fin n → ℝ` makes
  `(c, M) ↦ (1 + ε) • f c + (M.map f).sum` injective on `{p | p.2.card < N}` for
  every irrational `ε`, and every `g` into a nonempty `β` factors through it.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u v

private theorem exists_factor_of_injOn_nonempty {α γ β : Type*}
    [Nonempty β] (s : α → γ) (S : Set α) (hs : Set.InjOn s S)
    (g : α → β) :
    ∃ φ : γ → β, ∀ x ∈ S, g x = φ (s x) := by
  obtain ⟨φ, hφ⟩ := (Function.factorsThrough_iff (fun x : S => g x) (f := fun x : S => s x)).mp
    fun x y h => congrArg g (hs x.2 y.2 h)
  exact ⟨φ, fun x hx => congrFun hφ ⟨x, hx⟩⟩

/-- If `C` is countable then so are the exact 1-WL colors at every round `k`:
`Countable C → Countable (WLColor C k)`. Colors are as in Xu, Hu, Leskovec and
Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem countable_wlColor {C : Type u} [Countable C] (k : ℕ) :
    Countable (WLColor C k) := by
  induction k with
  | zero => exact ‹Countable C›
  | succ k ih => exact (inferInstance : Countable (WLColor C k × Multiset (WLColor C k)))

/-- If `X` is countable then some idealized update function `f : X → ℝ` makes,
for every irrational `ε` (`Irrational ε`), the GIN update
`(c, M) ↦ (1 + ε) * f c + (M.map f).sum` injective on `{p | p.2.card < N}`,
and every `g : X → Multiset X → β` with `β` nonempty factor as
`g c M = φ ((1 + ε) * f c + (M.map f).sum)` there. The GIN form of Xu, Hu,
Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem exists_gin_sum_universal_bounded_multiset {X : Type u} [Countable X] (N : ℕ) :
    ∃ f : X → ℝ,
      ∀ ε : ℝ, Irrational ε →
        Set.InjOn
          (fun p : X × Multiset X => (1 + ε) * f p.1 + (p.2.map f).sum)
          {p | p.2.card < N} ∧
        ∀ {β : Type v} [Nonempty β] (g : X → Multiset X → β),
          ∃ φ : ℝ → β, ∀ c : X, ∀ M : Multiset X, M.card < N →
            g c M = φ ((1 + ε) * f c + (M.map f).sum) := by
  obtain ⟨fq, hfinj, hfinjOn⟩ :=
    Multiset.exists_rat_sum_injOn_bounded_multiset (X := X) N
  refine ⟨fun x => (fq x : ℝ), fun ε hε => ?_⟩
  have hgin : Set.InjOn (fun p : X × Multiset X =>
      (1 + ε) * (fq p.1 : ℝ) + (p.2.map (fun x => (fq x : ℝ))).sum) {p | p.2.card < N} := by
    rintro ⟨c₁, M₁⟩ h₁ ⟨c₂, M₂⟩ h₂ heq
    simp only [Multiset.sum_map_ratCast] at heq
    by_cases h : c₁ = c₂
    · subst h
      exact Prod.ext rfl (hfinjOn h₁ h₂ (Rat.cast_injective (add_left_cancel heq)))
    · have hd : (fq c₁ : ℝ) - fq c₂ ≠ 0 :=
        sub_ne_zero.mpr fun he => h (hfinj (Rat.cast_injective he))
      refine (hε.ne_rat
        (((M₂.map fq).sum - (M₁.map fq).sum + (fq c₂ - fq c₁)) / (fq c₁ - fq c₂)) ?_).elim
      rw [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_sub, Rat.cast_sub, eq_div_iff hd]
      linear_combination heq
  refine ⟨hgin, fun g => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_factor_of_injOn_nonempty _ _ hgin (fun p => g p.1 p.2)
  exact ⟨φ, fun c M hm => hφ (c, M) hm⟩

/-- If `X` is countable and `n ≠ 0` (`[NeZero n]`) then some idealized update
function `f : X → Fin n → ℝ` makes, for every irrational `ε`, the vector GIN
update `(c, M) ↦ (1 + ε) • f c + (M.map f).sum` injective on
`{p | p.2.card < N}`, and every `g : X → Multiset X → β` with `β` nonempty
factor as `g c M = φ ((1 + ε) • f c + (M.map f).sum)` there. The vector GIN form
of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*,
ICLR 2019. -/
theorem exists_gin_vec_sum_universal_bounded_multiset {X : Type u} [Countable X]
    (N n : ℕ) [NeZero n] :
    ∃ f : X → Fin n → ℝ,
      ∀ ε : ℝ, Irrational ε →
        Set.InjOn
          (fun p : X × Multiset X => (1 + ε) • f p.1 + (p.2.map f).sum)
          {p | p.2.card < N} ∧
        ∀ {β : Type v} [Nonempty β] (g : X → Multiset X → β),
          ∃ φ : (Fin n → ℝ) → β, ∀ c : X, ∀ M : Multiset X, M.card < N →
            g c M = φ ((1 + ε) • f c + (M.map f).sum) := by
  obtain ⟨fs, hgin⟩ := exists_gin_sum_universal_bounded_multiset (X := X) (N := N)
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  refine ⟨fun x _ => fs x, fun ε hε => ?_⟩
  have happ (c : X) (M : Multiset X) :
      ((1 + ε) • (fun _ => fs c) + (M.map fun x _ => fs x).sum : Fin n → ℝ) i₀ =
        (1 + ε) * fs c + (M.map fs).sum := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Multiset.sum_map_apply_eq fs _ M i₀ fun _ => rfl]
  refine ⟨fun p₁ h₁ p₂ h₂ heq => (hgin ε hε).1 h₁ h₂ ?_, fun g => ?_⟩
  · simpa only [happ] using congrFun heq i₀
  · obtain ⟨φ, hφ⟩ := (hgin ε hε).2 g
    exact ⟨fun v => φ (v i₀), fun c M hm => (hφ c M hm).trans (congrArg φ (happ c M).symm)⟩

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
