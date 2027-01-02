/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeFourier
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeParameters
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeGreedy

open Finset Module

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {k : Type*} [Field k] [Algebra (ZMod l) k]

-- A common phase kernel gives a whole line of words at every place. With
-- no common kernel we instead impose a chosen number of phase conditions.
private theorem choose_words {ξ : k} (hξ : IsPrimitiveRoot ξ p) (hp : 29 ≤ p) (hl : 3 ≤ l)
    (hlp : l < p) {s : ℕ} (hs : 4 ≤ s) (hd : p - 1 ≤ 2 * s ^ 2) (hs' : (s + 1) ^ 2 ≤ p)
    (L : Idx p → code p l →ₗ[ZMod l] ZMod l) (hneg : ∀ i v, L (-i) v = -L i v) :
    ∃ (a : Idx p) (S : Finset (Idx p)) (V : Finset (code p l)),
      (∀ i ∈ S, ∀ e ∈ V, L i e = 0) ∧
      Set.InjOn (fourier (ξ ^ (a : ZMod p).val)) (V : Set (code p l)) ∧
      ((S.card = p - 1 ∧ 3 ≤ V.card) ∨
        (2 * s ≤ S.card ∧ ∃ f : ℕ, V.card = l ^ f ∧ p < 2 * V.card)) := by
  classical
  by_cases hsep : ∀ e, e ≠ 0 → ∃ i, L i e ≠ 0
  · have hne (i : Idx p) : i ≠ -i := by
      intro h
      have hi : (i : ZMod p) = -(i : ZMod p) := congrArg Units.val h
      have h2 : (2 : ZMod p) = 0 := by
        apply mul_right_cancel₀ (Units.ne_zero i)
        rw [two_mul, zero_mul, eq_neg_iff_add_eq_zero.mp hi]
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by
        simpa using h2))
      omega
    let Y := fourierMap p l ξ
    obtain ⟨S, U, hS, hU, hdim⟩ := greedy_selection Y L hneg hne hsep (code_rank hp hl hs')
    obtain ⟨V, hvU, hinj, hcard⟩ := select_preimages Y U
    rw [ZMod.card] at hcard
    refine ⟨1, S, V, (fun i hi e he => hU i hi e (hvU e he)), ?_, Or.inr ⟨hS, _, hcard, ?_⟩⟩
    · rw [Units.val_one, ZMod.val_one, pow_one]
      exact hinj
    · rw [hcard]
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hdim))
      rcases le_total (finrank (ZMod l) Y.range) s with h | h
      · rw [min_eq_left h]; exact fourier_large hξ hp hl hlp
      · rw [min_eq_right h]; exact sqrt_power hs hl hd
  · push Not at hsep
    obtain ⟨e, he, hle⟩ := hsep
    obtain ⟨a, ha⟩ := not_forall.mp (mt (fourier_separates hξ) he)
    let Y := fourierMap p l (ξ ^ (a : ZMod p).val)
    let g : ZMod l → code p l := fun c => c • e
    have hi : Function.Injective (Y ∘ g) := by
      intro u v h
      simp only [Function.comp_apply, g, map_smul, Algebra.smul_def] at h
      exact (algebraMap (ZMod l) k).injective (mul_right_cancel₀ (show Y e ≠ 0 from ha) h)
    have hg : Function.Injective g := fun _ _ h => hi (congrArg Y h)
    refine ⟨a, univ, univ.image g, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · intro i _ w hw
      obtain ⟨c, -, rfl⟩ := mem_image.mp hw
      simp [g, hle]
    · intro u hu v hv h
      obtain ⟨b, -, rfl⟩ := mem_image.mp hu
      obtain ⟨c, -, rfl⟩ := mem_image.mp hv
      exact congrArg g (hi h)
    · rw [card_univ, ZMod.card_units]
    · rw [card_image_of_injective _ hg, card_univ, ZMod.card]
      exact hl

public theorem choose_phases {ξ : k} (hξ : IsPrimitiveRoot ξ p) (hp : 29 ≤ p) (hl : l = 3 ∨ l = 5)
    (L : Idx p → code p l →ₗ[ZMod l] ZMod l) (hneg : ∀ i v, L (-i) v = -L i v) :
    let s := Nat.sqrt p - 1
    let d := p - 1
    ∃ (a : Idx p) (S : Finset (Idx p)) (V : Finset (code p l)) (J M : ℕ),
      (∀ i ∈ S, ∀ e ∈ V, L i e = 0) ∧
      Set.InjOn (fourier (ξ ^ (a : ZMod p).val)) (V : Set (code p l)) ∧
      2 * M ≤ V.card * (J + 1) ∧ 2 * s ≤ S.card ∧ 2 * d ≤ M ∧
      8 * s * M ≤ 3 * p ^ 2 ∧
      60 * d * (l * J + l / 2 * d) + l * d ^ 2 ≤ 60 * l * S.card * M := by
  obtain ⟨hs, hd, hd', hs'⟩ := sqrt_bounds Fact.out hp
  obtain ⟨a, S, V, hS, hV, h⟩ := choose_words hξ hp (by omega : 3 ≤ l) (by omega) hs hd' hs' L hneg
  obtain ⟨J, M, hrest⟩ := choose_parameters hp hl hs hd hd' h
  exact ⟨a, S, V, J, M, hS, hV, hrest⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
