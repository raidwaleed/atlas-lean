/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LabelGlue

/-!
# Small axial twists preserving all the active labels
-/

@[expose] public section

open Group.Generators (exists_centralBounds)
open Group.Generators (CentralBounds)

open Set Filter Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G U Z Γ ι : Type*} [Group G] [Group U] [Group Γ] [MulAction G Z]
  [Finite ι] {P : Group.Generators Γ ι} {δ : ℝ} {ω : Ultrafilter ℕ}

private theorem _root_.Group.Generators.CentralBounds.guard_pow {B : ℕ}
    (h : CentralBounds Γ B) {a x : Γ}
    (ha : ¬ IsOfFinOrder a) (hc : Commute x a) : Guard a (x ^ (B * B.factorial + 1).factorial) := by
  let N := B * B.factorial + 1
  obtain ⟨c, hh⟩ := h.colours a
  obtain ⟨i, j, hij, he⟩ := Group.Generators.collision (Nat.card_fin N)
    (fun i => c (x ^ i.val))
  have hg := hh _ _ (hc.pow_left i.val) (hc.pow_left j.val) he ha
  have hp : (x ^ i.val)⁻¹ * x ^ j.val = x ^ (j.val - i.val) := by
    rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hp] at hg
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (m := j.val - i.val) (n := N) (by omega) (by omega)
  change Guard a (x ^ N.factorial)
  rw [hm, pow_mul]
  exact fun y hy => (hg y hy).pow_left m

private theorem exists_guard_power (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (ω : Ultrafilter ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ x a : Germ (ω : Filter ℕ) Γ,
      ¬ IsOfFinOrder a → Commute x a → Guard a (x ^ N) := by
  obtain ⟨B, hb⟩ := exists_centralBounds hP
  let N := (B * B.factorial + 1).factorial
  refine ⟨N, Nat.factorial_pos _, fun x a => ?_⟩
  induction x, a using Germ.inductionOn₂ with
  | _ x a =>
    intro ha hc
    have h := hb.eventually_infinite ha
    have he : ∀ᶠ k in ω, Commute (x k) (a k) := Germ.coe_eq.mp hc.eq
    exact (guard_germ_iff (a := a) (d := fun k => x k ^ N)).mpr
      ((h.and he).mono fun _ hk => hb.guard_pow hk.1 hk.2)

namespace Labels

variable {f : G →* U} (l : Labels f Z)

-- Labels carried by the entire group.
def active : Set U := {u | ∃ z, l.carries ⊤ z ∧ l.val z = u}

-- Being carried by the entire group is invariant under translation.
theorem active_smul (g : G) (z : Z) : l.carries ⊤ (g • z) ↔ l.carries ⊤ z := by
  have ht := l.conj g ⊤ z
  rwa [Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective] at ht

variable {L : Submodule ℤ ℝ} {f : G →* Germ (ω : Filter ℕ) Γ} (l : Labels f Z)

-- Choose a small twist respecting the active labels.
theorem small_twist (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (D : LineCoordinates G L) (hd : ∀ ε : ℝ, 0 < ε → ∃ z, D.Twist z ∧
      0 < (D.offset z : ℝ) ∧ (D.offset z : ℝ) < ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ z, D.Twist z ∧ 0 < (D.offset z : ℝ) ∧ (D.offset z : ℝ) < ε ∧
      f z ∈ Subgroup.centralizer l.active := by
  obtain ⟨N, hn, hp⟩ := exists_guard_power hP ω
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  obtain ⟨z, hz, hpos, hlt⟩ := hd (ε / N) (by positivity)
  obtain ⟨hf, ho⟩ := D.offset_pow hz.1 N
  have he : (D.offset (z ^ N) : ℝ) = N * (D.offset z : ℝ) := by
    rw [ho, Submodule.coe_smul_of_tower, nsmul_eq_mul]
  refine ⟨z ^ N, ⟨hf, ?_⟩, he.symm ▸ mul_pos hn' hpos, ?_, ?_⟩
  · intro g
    have heq := hz.conj_zpow g (N : ℤ)
    cases hg : D.flip g <;> simpa [hg, zpow_neg] using heq
  · rw [he, mul_comm]; exact (lt_div_iff₀ hn').mp hlt
  · rw [map_pow, Subgroup.mem_centralizer_iff]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, -, hna, hc⟩ := l.witness hu
    have ha : D.flip (a ^ 2) = false := by
      rw [pow_two, D.flip_mul]; cases D.flip a <;> rfl
    have hza : Commute z (a ^ 2) := by
      have eq := hz.2 (a ^ 2)
      rw [ha, ite_eq_right (by decide), mul_inv_eq_iff_eq_mul] at eq
      exact eq.symm
    have hi : ¬ IsOfFinOrder (f a ^ 2) := fun h => hna (h.of_pow (by decide : (2 : ℕ) ≠ 0))
    have hf' : Commute (f z) (f a ^ 2) := by rw [← map_pow]; exact hza.map f
    exact (hp _ _ hi hf' _ (hc.pow_right 2)).symm.eq

end Labels

end MathlibExt.GroupTheory.Shortening.Internal
