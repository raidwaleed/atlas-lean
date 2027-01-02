/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CubeNim
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Misère vertex Nim on a cube

For a set satisfying the misère outcome recursion (the terminal position is winning), the
losing positions are singletons and positions with equal counts on opposite faces and at least
four tokens in total. A vertex move removes at least one token from the faces incident to one
vertex. The theorem `cubeVertexNim_misere_pPositions` gives the list of cases for a position
`(a, b, c, A, B, C)` with `C` maximal, `a ≤ A`, `b ≤ B` and `a ≤ b`.

## References

* Balaji R. Kadam and A. J. Shaiju, *Variations of the Nim Game Played on a Cube*,
  INTEGERS 25 (2025), Article G2, pp. 1–14, Theorem 6 (pp. 7–8) and Theorem 2 (pp. 4–5).
* `MathlibExt.Combinatorics.CubeNim`: the normal-play balancing and exclusion properties from
  `cubeVertexNim_pPositions` are reused.
* `MathlibExt.Combinatorics.MisereCubeRotationNim`: the outcome induction follows the structure
  of `cubeRotationNim_misere_pPositions.classification`.
-/

namespace MetaMathlibExt

namespace cubeVertexNim_misere_pPositions

private abbrev Position := Fin 6 → ℕ

private def Balanced (p : Position) : Prop := p 0 = p 3 ∧ p 1 = p 4 ∧ p 2 = p 5

private def Losing (p : Position) : Prop :=
  (∑ i, p i) = 1 ∨ (Balanced p ∧ 4 ≤ ∑ i, p i)

private theorem move_total_lt {p q : Position} (hm : CubeVertexMove p q) :
    (∑ i, q i) < ∑ i, p i := by
  obtain ⟨_, _, _, _, _, _, hle, hne, _⟩ := hm
  exact Fintype.sum_strictMono (lt_of_le_of_ne hle hne)

private theorem move_keeps_face_of_pair {p q : Position} (hm : CubeVertexMove p q)
    {i j : Fin 6} (hij : i ≠ j) (haxis : i.val % 3 = j.val % 3) : q i = p i ∨ q j = p j := by
  obtain ⟨x, y, z, hx, hy, hz, _, _, hfix⟩ := hm
  have changed {k : Fin 6} (hk : q k ≠ p k) : k = x ∨ k = y ∨ k = z := by
    by_contra! h
    exact hk (hfix k h.1 h.2.1 h.2.2)
  by_contra! h
  rcases changed h.1 with rfl | rfl | rfl <;>
    rcases changed h.2 with h' | h' | h' <;> rw [h'] at hij haxis <;> simp_all

private theorem losing_no_move {p q : Position} (hp : Losing p) (hm : CubeVertexMove p q) :
    ¬ Losing q := by
  rcases hp with hp | ⟨hbp, hlarge⟩
  · have hlt := move_total_lt hm
    rintro (hq | ⟨_, hq⟩) <;> omega
  · rintro (ht | ⟨hbq, _⟩)
    · -- An untouched face from each pair retains at least half the original total.
      have h₁ := move_keeps_face_of_pair hm (i := 0) (j := 3) (by decide) rfl
      have h₂ := move_keeps_face_of_pair hm (i := 1) (j := 4) (by decide) rfl
      have h₃ := move_keeps_face_of_pair hm (i := 2) (j := 5) (by decide) rfl
      obtain ⟨ha, hb, hc⟩ := hbp
      rw [Fin.sum_univ_six] at ht hlarge
      omega
    · exact cubeVertexNim_pPositions.1 p q hbp hm hbq

private theorem exists_move {p : Position} (hp : 0 < ∑ i, p i) : ∃ q, CubeVertexMove p q := by
  obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff.mp hp
  -- Choose a vertex containing the positive face `i` and empty just that face.
  have vertex : ∀ i : Fin 6, ∃ x y z : Fin 6, x.val % 3 = 0 ∧ y.val % 3 = 1 ∧ z.val % 3 = 2 ∧
      ∀ k, k ≠ x → k ≠ y → k ≠ z → k ≠ i := by decide
  obtain ⟨x, y, z, hx, hy, hz, hout⟩ := vertex i
  exact ⟨Function.update p i 0, x, y, z, hx, hy, hz,
    update_le_iff.mpr ⟨Nat.zero_le _, fun _ _ => le_rfl⟩,
    Function.update_ne_self_iff.mpr hi.ne,
    fun k hkx hky hkz => Function.update_of_ne (hout k hkx hky hkz) _ _⟩

private theorem move_to_losing {p : Position} (hp : 0 < ∑ i, p i) (hn : ¬ Losing p) :
    ∃ q, CubeVertexMove p q ∧ Losing q := by
  -- Start with normal-play balancing, allowing it to do nothing when already balanced.
  obtain ⟨b, ⟨hb₀, hb₁, hb₂⟩, x, y, z, hx, hy, hz, hle, hfix⟩ : ∃ b, Balanced b ∧
      ∃ x y z : Fin 6, x.val % 3 = 0 ∧ y.val % 3 = 1 ∧ z.val % 3 = 2 ∧ b ≤ p ∧
        ∀ k, k ≠ x → k ≠ y → k ≠ z → b k = p k := by
    by_cases h : Balanced p
    · exact ⟨p, h, 0, 1, 2, rfl, rfl, rfl, le_rfl, fun _ _ _ _ => rfl⟩
    · obtain ⟨b, ⟨x, y, z, hx, hy, hz, hle, _, hfix⟩, hb⟩ := cubeVertexNim_pPositions.2 p h
      exact ⟨b, hb, x, y, z, hx, hy, hz, hle, hfix⟩
  suffices ∃ q ≤ p, (∀ k, k ≠ x → k ≠ y → k ≠ z → q k = p k) ∧ Losing q by
    obtain ⟨q, hqp, hkeep, hq⟩ := this
    exact ⟨q, ⟨x, y, z, hx, hy, hz, hqp, fun h => hn (h ▸ hq), hkeep⟩, hq⟩
  by_cases hlarge : 4 ≤ ∑ i, b i
  · exact ⟨b, hle, hfix, Or.inr ⟨⟨hb₀, hb₁, hb₂⟩, hlarge⟩⟩
  by_cases hzero : ∑ i, b i = 0
  · -- The untouched faces are empty, so keep one token on any positive face of `p`.
    obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff.mp hp
    have hqp : Pi.single i 1 ≤ p := update_le_iff.mpr ⟨hi, fun _ _ => Nat.zero_le _⟩
    refine ⟨Pi.single i 1, hqp, fun k hkx hky hkz => ?_, Or.inl (by simp)⟩
    have hpk := (hfix k hkx hky hkz).symm.trans (Finset.sum_eq_zero_iff.mp hzero k (by simp))
    exact le_antisymm (hqp k) (hpk ▸ Nat.zero_le _)
  · -- The balanced position has two opposite unit heaps. Empty the selected faces.
    refine ⟨fun k => if k = x ∨ k = y ∨ k = z then 0 else b k, fun k => ?_,
      fun k hkx hky hkz => by simp [*], Or.inl ?_⟩
    · dsimp only
      split
      exacts [Nat.zero_le _, hle k]
    · rw [Fin.sum_univ_six] at hlarge hzero ⊢
      have hx' : x = 0 ∨ x = 3 := by omega
      have hy' : y = 1 ∨ y = 4 := by omega
      have hz' : z = 2 ∨ z = 5 := by omega
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        simp <;> omega

private theorem classification (P : Set Position)
    (hP : ∀ p, p ∈ P ↔ (∃ q, CubeVertexMove p q) ∧ ∀ q, CubeVertexMove p q → q ∉ P)
    (p : Position) : p ∈ P ↔ Losing p := by
  have ih (q : Position) (hm : CubeVertexMove p q) : q ∈ P ↔ Losing q :=
    classification P hP q
  rw [hP p]
  constructor
  · rintro ⟨⟨q, hm⟩, hout⟩
    by_contra hn
    obtain ⟨r, hr, hlose⟩ := move_to_losing (Nat.zero_lt_of_lt (move_total_lt hm)) hn
    exact hout r hr ((ih r hr).mpr hlose)
  · intro hp
    have hpos : 0 < ∑ i, p i := by rcases hp with h | ⟨_, h⟩ <;> omega
    exact ⟨exists_move hpos, fun q hm hmem => losing_no_move hp hm ((ih q hm).mp hmem)⟩
termination_by ∑ i, p i
decreasing_by exact move_total_lt hm

end cubeVertexNim_misere_pPositions

open cubeVertexNim_misere_pPositions in
/-- **Misère P-positions of vertex Nim on a cube.** Write a position of the cube game as
$p = (a, b, c, A, B, C)$, the numbers of tokens on the six faces of a cube, where the faces
carrying $A$, $B$, $C$ are opposite those carrying $a$, $b$, $c$; a vertex move removes at
least one token in total from the three faces at one vertex (one face from each opposite pair).
Let $P$ be any set of positions such that $p \in P$ if and only if $p$ has a vertex move and
no vertex move from $p$ leads to a position in $P$ (the misère P-positions). Then for every
position $p$ with $a \le A$, $b \le B$, $a \le b$ and $C$ at least every entry of $p$, we have
$p \in P$ if and only if either $a = A$, $b = B$, $c = C$ and $C \ge 2$ all hold, or $p$ is one
of $(0, 0, 0, 0, 0, 1)$, $(0, 1, 1, 0, 1, 1)$ and $(1, 1, 1, 1, 1, 1)$.

Source: Balaji R. Kadam and A. J. Shaiju, *Variations of the Nim Game Played on a Cube*,
INTEGERS 25 (2025), Article G2, Theorem 6 (`integers-2025-G2-thm-6`). -/
public theorem cubeVertexNim_misere_pPositions (P : Set (Fin 6 → ℕ))
    (hP : ∀ p, p ∈ P ↔ (∃ q, CubeVertexMove p q) ∧ ∀ q, CubeVertexMove p q → q ∉ P)
    (p : Fin 6 → ℕ) (hC : ∀ k, p k ≤ p 5) (ha : p 0 ≤ p 3) (hb : p 1 ≤ p 4) (hab : p 0 ≤ p 1) :
    p ∈ P ↔ (p 0 = p 3 ∧ p 1 = p 4 ∧ p 2 = p 5 ∧ 2 ≤ p 5) ∨ p = ![0, 0, 0, 0, 0, 1] ∨
      p = ![0, 1, 1, 0, 1, 1] ∨ p = ![1, 1, 1, 1, 1, 1] := by
  have hvec (v : Fin 6 → ℕ) : p = v ↔
      p 0 = v 0 ∧ p 1 = v 1 ∧ p 2 = v 2 ∧ p 3 = v 3 ∧ p 4 = v 4 ∧ p 5 = v 5 := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp only [classification P hP, Losing, Balanced, Fin.sum_univ_six, hvec, Matrix.cons_val]
  constructor
  · have h₂ := hC 2
    have h₃ := hC 3
    have h₄ := hC 4
    rintro (hsingle | ⟨⟨ha', hb', hc'⟩, htotal⟩)
    · exact Or.inr (Or.inl (by omega))
    · by_cases hlarge : 2 ≤ p 5
      · exact Or.inl ⟨ha', hb', hc', hlarge⟩
      · by_cases hzero : p 0 = 0
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
  · rintro (h | h | h | h) <;> omega

end MetaMathlibExt
