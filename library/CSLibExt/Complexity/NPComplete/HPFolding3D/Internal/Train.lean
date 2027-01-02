/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Frame
public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Loops
import Mathlib.Tactic

/-!
# Blocks on the free edge joined by loops

Given places for a sequence of blocks on the free edge, each block is joined to the next one by a
loop in a plane of its own.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

/- The region of loops in the planes `y = -h` with `lo ≤ h < hi` whose ends are in `F`. -/
def Planes (u lo hi : ℕ) (F : ℤ → ℤ → Prop) (p : Point) : Prop :=
  -1 ≤ p.2.2 ∧ p.2.1 ≤ -2 ∧ ((-hi < p.2.1 ∧ p.2.1 ≤ -lo ∧
    (p.1 ≤ -1 ∨ p.2.2 = -1 ∨ p.2.2 = u + 2)) ∨ F p.1 p.2.2)

variable {u : ℕ}

theorem Loop.planes {h lo hi : ℕ} {a b : ℤ × ℤ} {F : ℤ → ℤ → Prop} (hh : 2 ≤ h) (hlo : lo ≤ h)
    (hhi : h < hi) (ha : F a.1 a.2) (hb : F b.1 b.2) (ha' : -1 ≤ a.2) (hb' : -1 ≤ b.2) {p : Point}
    (hp : Loop u h a b p) : Planes u lo hi F p := by
  rcases hp with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩⟩
  · exact ⟨h₂, by omega, .inl ⟨by omega, by omega, h₃⟩⟩
  · exact ⟨by omega, h₂, .inr (by rwa [h₃, h₄])⟩
  · exact ⟨by omega, h₂, .inr (by rwa [h₃, h₄])⟩

/- Loops in different planes and with different ends are disjoint. -/
theorem Planes.disjoint {lo hi lo' hi' : ℕ} {F F' : ℤ → ℤ → Prop} (hh : hi ≤ lo' ∨ hi' ≤ lo)
    (hF : ∀ x z, F x z → 0 ≤ x ∧ 0 ≤ z ∧ z ≤ u + 1)
    (hF' : ∀ x z, F' x z → 0 ≤ x ∧ 0 ≤ z ∧ z ≤ u + 1)
    (hFF : ∀ x z, F x z → F' x z → False) {p : Point} (hp : Planes u lo hi F p)
    (hp' : Planes u lo' hi' F' p) : False := by
  obtain ⟨-, -, ⟨h₁, h₂, h₃⟩ | h₁⟩ := hp <;> obtain ⟨-, -, ⟨h₁', h₂', h₃'⟩ | h₁'⟩ := hp'
  · omega
  · have := hF' _ _ h₁'; omega
  · have := hF _ _ h₁; omega
  · exact hFF _ _ h₁ h₁'

theorem Planes.mono {lo hi lo' hi' : ℕ} {F F' : ℤ → ℤ → Prop} (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi')
    (hF : ∀ x z, F x z → F' x z) {p : Point} (hp : Planes u lo hi F p) : Planes u lo' hi' F' p := by
  obtain ⟨h, h', ⟨h₃, h₄, h₅⟩ | h₃⟩ := hp
  · exact ⟨h, h', .inl ⟨by omega, by omega, h₅⟩⟩
  · exact ⟨h, h', .inr (hF _ _ h₃)⟩

theorem Shell.not_planes {m lo hi : ℕ} {E : Point → Prop} {F : ℤ → ℤ → Prop} {p : Point}
    (hp : Shell m E p) (hp' : Planes u lo hi F p) : False := by
  have := hp.2.1
  have := hp'.2.1
  omega

theorem Shell.disjoint {m : ℕ} {E E' : Point → Prop} (h : ∀ q, E q → E' q → False) {p : Point}
    (hp : Shell m E p) (hp' : Shell m E' p) : False := h _ hp.1 hp'.1

/- The places taken by the first `n + 1` blocks. -/
def Taken (z : ℕ → ℤ) (k : ℕ → ℕ) (n : ℕ) (t : ℤ) : Prop := ∃ i ≤ n, z i ≤ t ∧ t < z i + k i

/- The region of the blocks and the loops between them. -/
def Train (u lo : ℕ) (z : ℕ → ℤ) (k : ℕ → ℕ) (n : ℕ) (p : Point) : Prop :=
  Shell (u + 2) (fun q => q.1 = 0 ∧ q.2.1 = 0 ∧ Taken z k n q.2.2) p ∨
    Planes u lo (lo + n) (fun x t => x = 0 ∧ Taken z k n t ∧ t ≠ z 0 ∧ t ≠ z n + k n - 1) p

/- The blocks `0, …, n` and the loops of length `g` between them form a route. Block `i` has `k i`
beads and starts at the place `z i`. -/
theorem train {lo g n : ℕ} {z : ℕ → ℤ} {k : ℕ → ℕ} (hlo : 3 ≤ lo)
    (hk : ∀ i ≤ n, 0 < k i ∧ k i % 2 = 0) (hz : ∀ i ≤ n, 1 ≤ z i ∧ z i + k i ≤ u + 1)
    (hd : ∀ i j, i < j → j ≤ n → z i + k i ≤ z j ∨ z j + k j ≤ z i)
    (hg : ∀ i < n, ∃ x ≥ 1, g + 3 = 2 * (lo + i) + 2 * x + (z (i + 1) - (z i + k i - 1)).natAbs) :
    Route (u + 2) (Data.word ((List.range n).map fun i => (k i, g)) ++ beads (k n)) (0, -1, z 0)
      (0, -1, z n + k n - 1) (Train u lo z k n) := by
  induction n with
  | zero =>
    have := free_run (hk 0 le_rfl).1 (hk 0 le_rfl).2 (hz 0 le_rfl).1 (hz 0 le_rfl).2
    refine this.mono fun p hp => .inl (hp.mono ?_)
    rintro q ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, 0, le_rfl, h₃, h₄⟩
  | succ n ih =>
    have r := ih (fun i hi => hk i (by omega)) (fun i hi => hz i (by omega))
      (fun i j hij hj => hd i j hij (by omega)) fun i hi => hg i (by omega)
    obtain ⟨x, hx, hgx⟩ := hg n (by omega)
    have hkn := hk n (by omega)
    have hzn := hz n (by omega)
    have hkn' := hk (n + 1) le_rfl
    have hzn' := hz (n + 1) le_rfl
    have hdn := hd n (n + 1) (by omega) le_rfl
    have r₁ := loop (u := u) (h := lo + n) (by omega) hx (z := z n + k n - 1) (z' := z (n + 1))
      (by omega) (by omega) (by omega) (by omega) (by omega) hgx
    have r₂ := free_run hkn'.1 hkn'.2 hzn'.1 hzn'.2
    have hw : Data.word ((List.range (n + 1)).map fun i => (k i, g)) ++ beads (k (n + 1)) =
        (Data.word ((List.range n).map fun i => (k i, g)) ++ beads (k n)) ++
          (List.replicate g false ++ beads (k (n + 1))) := by
      rw [List.range_succ, List.map_append, Data.word, List.flatMap_append]
      simp [Data.word]
    rw [hw]
    -- The place of a block is not taken by an earlier one.
    have new {t : ℤ} (ht : Taken z k n t) (h : z (n + 1) ≤ t ∧ t < z (n + 1) + k (n + 1)) :
        False := by
      obtain ⟨i, hi, h₁⟩ := ht
      have := hd i (n + 1) (by omega) le_rfl
      omega
    have old {t : ℤ} (ht : Taken z k n t) : Taken z k (n + 1) t := by
      obtain ⟨i, hi, h₁⟩ := ht
      exact ⟨i, by omega, h₁⟩
    have last : Taken z k n (z n + k n - 1) := ⟨n, le_rfl, by omega⟩
    have next : Taken z k (n + 1) (z (n + 1)) := ⟨n + 1, le_rfl, by omega⟩
    have bound {t : ℤ} (ht : Taken z k n t) : 0 ≤ t ∧ t ≤ u + 1 := by
      obtain ⟨i, hi, h₁⟩ := ht
      have := hz i (by omega)
      omega
    have first : Taken z k n (z 0) := ⟨0, by omega, by have := hk 0 (by omega); omega⟩
    have hP : ∀ p, Loop u (lo + n) (0, z n + k n - 1) (0, z (n + 1)) p →
        Planes u (lo + n) (lo + (n + 1))
          (fun x t => x = 0 ∧ (t = z n + k n - 1 ∨ t = z (n + 1))) p :=
      fun p hp => hp.planes (by omega) le_rfl (by omega) ⟨rfl, .inl rfl⟩ ⟨rfl, .inr rfl⟩
        (by dsimp only; omega) (by dsimp only; omega)
    refine (r.append (r₁.append r₂ ?_ ?_) ?_ ?_).mono ?_
    · unfold Near; dsimp only; omega
    · exact fun p hp hp' => hp'.not_planes (hP p hp)
    · unfold Near; dsimp only; omega
    · rintro p (hp | hp) (hp' | hp')
      · exact hp.not_planes (hP p hp')
      · exact hp.disjoint (fun q h h' => new h.2.2 ⟨h'.2.2.1, h'.2.2.2⟩) hp'
      · refine hp.disjoint (.inl le_rfl) (fun x t h => ?_) (fun x t h => ?_) (fun x t h h' => ?_)
          (hP p hp')
        · have := bound h.2.1; have := h.1; omega
        · have := bound last; have := h.1; omega
        · rcases h'.2 with e | e
          · exact h.2.2.2 e
          · exact new h.2.1 ⟨by omega, by omega⟩
      · exact hp'.not_planes hp
    · have ne₁ : z n + k n - 1 ≠ z 0 := by
        intro e
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · omega
        · have := hd 0 n hn (by omega)
          have := hk 0 (by omega)
          omega
      have ne₂ : z (n + 1) ≠ z 0 := fun e => new first ⟨by omega, by omega⟩
      rintro p ((hp | hp) | (hp | hp))
      · exact .inl (hp.mono fun q h => ⟨h.1, h.2.1, old h.2.2⟩)
      · exact .inr (hp.mono le_rfl (by omega) fun x t h =>
          ⟨h.1, old h.2.1, h.2.2.1, fun e => new h.2.1 ⟨by omega, by omega⟩⟩)
      · refine .inr ((hP p hp).mono (by omega) le_rfl fun x t h => ⟨h.1, ?_⟩)
        rcases h.2 with rfl | rfl
        · exact ⟨old last, ne₁, fun e => new last ⟨by omega, by omega⟩⟩
        · exact ⟨next, ne₂, by omega⟩
      · exact .inl (hp.mono fun q h => ⟨h.1, h.2.1, n + 1, le_rfl, h.2.2⟩)

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
