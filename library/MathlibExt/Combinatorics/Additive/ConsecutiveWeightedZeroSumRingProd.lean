/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max

/-!
# Consecutive weighted zero sums in products of rings and modules

If the consecutive weighted zero-sum constants for two modules over possibly different rings
and for their product with product weights all exist, the product constant is at least the
product of the two factor constants. Finiteness of the modules in the source is not needed
once existence of the constants is assumed.

## References

- Santanu Mondal, Krishnendu Paul and Shameek Paul,
  *On Unit-Weighted Zero-Sum Constants of $\mathbb{Z}_n$*,
  INTEGERS 24 (2024), Article A38, pp. 1–16, Theorem 2.3 (pp. 3–4).
  https://math.colgate.edu/~integers/y38/y38.pdf
- For the interval-pullback approach, see `hasConsecutiveSum_of_embedding` in ATLAS pull request
  https://github.com/facebookresearch/atlas-lean/pull/8041. Here the pulled-back
  interval runs from the least to the greatest index that the embedding sends into the given one.
-/

namespace MetaMathlibExt

open Finset

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence of consecutive terms; `C_A(M)` is its least element. -/
local notation "consecutiveSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → R, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0}

/-- **Projection of a consecutive zero sum along an increasing embedding.** Let `R` be a ring, `M`
an `R`-module, `A` a set in `R`, `f` an order embedding of `Fin m` into `Fin L`, and `x`, `w`
sequences in `M` with `w (f j) = x j` for all `j` (`hw`). Suppose that `w` vanishes at the indices
in `Icc s t` outside the range of `f` (`hzero`), that `f` takes some value in `Icc s t` (`hne`),
that the weights `a i` lie in `A` for `i` in `Icc s t` (`ha`), and that the `a`-weighted sum of `w`
over `Icc s t` is zero (`hsum`). Then `x` has an `A`-weighted zero-sum subsequence of consecutive
terms. -/
private theorem exists_zeroSum_of_orderEmbedding {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {A : Set R} {m L : ℕ} (f : Fin m ↪o Fin L) {x : Fin m → M} {w : Fin L → M}
    {a : Fin L → R} {s t : Fin L} (hw : ∀ j, w (f j) = x j)
    (hzero : ∀ i ∈ Icc s t, i ∉ Set.range f → w i = 0) (hne : ∃ j, f j ∈ Icc s t)
    (ha : ∀ i ∈ Icc s t, a i ∈ A) (hsum : ∑ i ∈ Icc s t, a i • w i = 0) :
    ∃ u v : Fin m, u ≤ v ∧
      ∃ b : Fin m → R, (∀ j ∈ Icc u v, b j ∈ A) ∧ ∑ j ∈ Icc u v, b j • x j = 0 := by
  -- As `f` is monotone, the indices sent into `Icc s t` fill the interval between their extremes.
  let p : Finset (Fin m) := {j | f j ∈ Icc s t}
  have hp : p.Nonempty := hne.imp fun _ => (mem_filter_univ _).mpr
  have hmem (j : Fin m) : j ∈ Icc (p.min' hp) (p.max' hp) ↔ f j ∈ Icc s t := by
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · have hu := (mem_filter_univ _).mp (p.min'_mem hp)
      have hv := (mem_filter_univ _).mp (p.max'_mem hp)
      rw [mem_Icc] at hj hu hv ⊢
      exact ⟨hu.1.trans (f.monotone hj.1), (f.monotone hj.2).trans hv.2⟩
    · have hj' : j ∈ p := (mem_filter_univ _).mpr hj
      exact mem_Icc.mpr ⟨p.min'_le j hj', p.le_max' j hj'⟩
  refine ⟨_, _, p.min'_le_max' hp, a ∘ f, fun j hj => ha _ ((hmem j).mp hj),
    (sum_of_injOn f f.injective.injOn (fun j hj => (hmem j).mp hj) (fun i hi hni => ?_)
      fun j _ => by rw [hw, Function.comp_apply]).trans hsum⟩
  rw [hzero i hi fun ⟨j, hj⟩ => hni ⟨j, (hmem j).mpr (hj ▸ hi), hj⟩, smul_zero]

-- Repeat the first word, placing the terms of the second word at the ends of all but the last
-- block. Quotient and remainder by `cA` are the block and the within-block index, respectively.
private theorem exists_badProductWord {R R' M N : Type*} [Ring R] [Ring R']
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N] (A : Set R) (B : Set R')
    {cA cB : ℕ} (hA : IsLeast (consecutiveSet R M A) cA)
    (hB : IsLeast (consecutiveSet R' N B) cB) :
    ∃ z : Fin (cA * cB - 1) → M × N, ¬ ∃ s t : Fin (cA * cB - 1), s ≤ t ∧
      ∃ a : Fin (cA * cB - 1) → R × R', (∀ i ∈ Icc s t, a i ∈ A ×ˢ B) ∧
        ∑ i ∈ Icc s t, ((a i).1 • (z i).1, (a i).2 • (z i).2) = 0 := by
  have hApos : 0 < cA := hA.1.1
  have hBpos : 0 < cB := hB.1.1
  obtain ⟨x, hx⟩ : ∃ x : Fin (cA - 1) → M, ¬ ∃ s t : Fin (cA - 1), s ≤ t ∧
      ∃ a : Fin (cA - 1) → R, (∀ i ∈ Icc s t, a i ∈ A) ∧ ∑ i ∈ Icc s t, a i • x i = 0 := by
    apply not_forall.mp
    intro hAll
    obtain ⟨s, _⟩ := hAll (fun _ => 0)
    exact (show ¬ cA ≤ cA - 1 by omega) (hA.2 ⟨Nat.zero_lt_of_lt s.isLt, hAll⟩)
  obtain ⟨y, hy⟩ : ∃ y : Fin (cB - 1) → N, ¬ ∃ s t : Fin (cB - 1), s ≤ t ∧
      ∃ b : Fin (cB - 1) → R', (∀ i ∈ Icc s t, b i ∈ B) ∧ ∑ i ∈ Icc s t, b i • y i = 0 := by
    apply not_forall.mp
    intro hAll
    obtain ⟨s, _⟩ := hAll (fun _ => 0)
    exact (show ¬ cB ≤ cB - 1 by omega) (hB.2 ⟨Nat.zero_lt_of_lt s.isLt, hAll⟩)
  let L := cA * cB - 1
  have divLt (i : Fin L) : i.val / cA < cB := by
    apply (Nat.div_lt_iff_lt_mul hApos).2
    have hi := i.isLt
    rw [Nat.mul_comm]
    omega
  have modLe (i : Fin L) : i.val % cA ≤ cA - 1 := by
    have := Nat.mod_lt i.val hApos
    omega
  have divSep (i : Fin L) (hi : ¬ i.val % cA < cA - 1) : i.val / cA < cB - 1 := by
    have hmod := modLe i
    have hsplit := Nat.mod_add_div i.val cA
    have heq : cA * (i.val / cA + 1) = i.val + 1 := by
      rw [Nat.mul_succ]
      omega
    have hlt : cA * (i.val / cA + 1) < cA * cB := by
      rw [heq]
      have := i.isLt
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  let z (i : Fin L) : M × N :=
    if hi : i.val % cA < cA - 1 then (x ⟨_, hi⟩, 0) else (0, y ⟨_, divSep i hi⟩)
  let sep : Fin (cB - 1) ↪o Fin L := OrderEmbedding.ofStrictMono
    (fun j => ⟨cA * j.val + (cA - 1), by
      have hc := Nat.mul_le_mul_left cA (show j.val + 1 ≤ cB - 1 from j.isLt)
      have hlt := Nat.mul_lt_mul_of_pos_left (show cB - 1 < cB by omega) hApos
      rw [Nat.mul_succ] at hc
      change _ < cA * cB - 1
      omega⟩)
    (fun i j hij => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij hApos) _)
  have hsep_mod (j : Fin (cB - 1)) : (sep j).val % cA = cA - 1 := by
    change (cA * j.val + (cA - 1)) % cA = cA - 1
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsep_div (j : Fin (cB - 1)) : (sep j).val / cA = j.val := by
    change (cA * j.val + (cA - 1)) / cA = j.val
    rw [Nat.mul_add_div hApos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hnonsep (i : Fin L) (hi : ¬ i.val % cA < cA - 1) :
      sep ⟨i.val / cA, divSep i hi⟩ = i := by
    apply Fin.ext
    change cA * (i.val / cA) + (cA - 1) = i.val
    have := modLe i
    have := Nat.mod_add_div i.val cA
    omega
  refine ⟨z, ?_⟩
  rintro ⟨s, t, hst, a, ha, hsum⟩
  by_cases hseps : ∃ j, sep j ∈ Icc s t
  · -- The separators carry the second word, and every other term has second coordinate zero.
    exact hy (exists_zeroSum_of_orderEmbedding sep (w := fun i => (z i).2)
      (fun j => by simp [z, hsep_mod, hsep_div])
      (fun i _ hi => by
        by_cases hmod : i.val % cA < cA - 1
        · simp [z, hmod]
        · exact (hi ⟨_, hnonsep i hmod⟩).elim)
      hseps (fun i hi => (ha i hi).2) (by simpa using congrArg (AddMonoidHom.snd M N) hsum))
  · -- With no separators, the whole interval is in the block containing its first index.
    have hblock (i : Fin L) (hi : i ∈ Icc s t) : i.val / cA = s.val / cA := by
      have hle : s.val / cA ≤ i.val / cA := Nat.div_le_div_right (mem_Icc.mp hi).1
      by_contra hne
      have hlt : s.val / cA < i.val / cA := lt_of_le_of_ne hle (Ne.symm hne)
      let j : Fin (cB - 1) := ⟨s.val / cA, by have := divLt i; omega⟩
      apply hseps
      refine ⟨j, mem_Icc.mpr ⟨?_, le_trans ?_ (mem_Icc.mp hi).2⟩⟩
      · change s.val ≤ cA * (s.val / cA) + (cA - 1)
        have := Nat.mod_add_div s.val cA
        have := modLe s
        omega
      · change cA * (s.val / cA) + (cA - 1) ≤ i.val
        have hmul := Nat.mul_le_mul_left cA hlt
        rw [Nat.mul_succ] at hmul
        have := Nat.mod_add_div i.val cA
        omega
    let offset := cA * (s.val / cA)
    have hsize : offset + (cA - 1) ≤ L := by
      have hmul := Nat.mul_le_mul_left cA (divLt s)
      rw [Nat.mul_succ] at hmul
      omega
    let block : Fin (cA - 1) ↪o Fin L :=
      (Fin.natAddOrderEmb offset).trans (Fin.castLEOrderEmb hsize)
    have hpre (i : Fin L) (hi : i ∈ Icc s t) : ∃ j, block j = i := by
      have hm : i.val % cA < cA - 1 := by
        by_contra hm
        exact hseps ⟨_, hnonsep i hm ▸ hi⟩
      refine ⟨⟨_, hm⟩, Fin.ext ?_⟩
      change cA * (s.val / cA) + i.val % cA = i.val
      rw [← hblock i hi, Nat.add_comm, Nat.mod_add_div]
    have hs := left_mem_Icc.mpr hst
    refine hx (exists_zeroSum_of_orderEmbedding block (w := fun i => (z i).1) (fun j => ?_)
      (fun i hi hni => (hni (hpre i hi)).elim) ((hpre s hs).imp fun _ hj => by rwa [hj])
      (fun i hi => (ha i hi).1) (by simpa using congrArg (AddMonoidHom.fst M N) hsum))
    have he : (block j).val % cA = j.val := by
      change (cA * (s.val / cA) + j.val) % cA = j.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    simp [z, he]

/-- **Consecutive weighted zero-sum constant of a product with product weights.** Let $R$ and
$R'$ be rings, $M$ an $R$-module, $N$ an $R'$-module, $A \subseteq R$ and $B \subseteq R'$. Let
$C_A(M)$ be the least positive integer $k$, if one exists, such that every sequence
$x_1, \dots, x_k$ in $M$ has indices $s \le t$ and weights $a_s, \dots, a_t \in A$ with
$a_s x_s + \dots + a_t x_t = 0$, and define $C_B(N)$ in the same way. Let
$C_{A \times B}(M \times N)$ be the least positive integer $k$, if one exists, such that every
sequence $(y_1, z_1), \dots, (y_k, z_k)$ in $M \times N$ has indices $s \le t$ and weights
$(a_i, b_i) \in A \times B$ for $s \le i \le t$ with $\sum_{i=s}^{t} (a_i y_i, b_i z_i) = 0$. If
all three constants exist, then $C_{A \times B}(M \times N) \ge C_A(M) \, C_B(N)$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 2.3 (`integers-2024-A38-thm-2-3`). -/
public theorem consecutive_prod_ring_ge {R R' M N : Type*} [Ring R] [Ring R']
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N] (A : Set R) (B : Set R')
    {cA cB c : ℕ} (hA : IsLeast (consecutiveSet R M A) cA)
    (hB : IsLeast (consecutiveSet R' N B) cB)
    (h : IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → M × N, ∃ s t : Fin k, s ≤ t ∧
      ∃ a : Fin k → R × R', (∀ i ∈ Finset.Icc s t, a i ∈ A ×ˢ B) ∧
        ∑ i ∈ Finset.Icc s t, ((a i).1 • (x i).1, (a i).2 • (x i).2) = 0} c) :
    cA * cB ≤ c := by
  by_contra! hlt
  obtain ⟨z, hz⟩ := exists_badProductWord A B hA hB
  have hc : c ≤ cA * cB - 1 := by omega
  obtain ⟨s, t, hst, a, ha, hsum⟩ := h.1.2 (fun i => z (Fin.castLE hc i))
  let b (i : Fin (cA * cB - 1)) : R × R' := if hi : i.val < c then a ⟨_, hi⟩ else 0
  have himage := Fin.map_castLEEmb_Icc hc (a := s) (b := t)
  have hb (i : Fin c) : b (Fin.castLE hc i) = a i := dite_eq_left i.isLt
  refine hz ⟨Fin.castLE hc s, Fin.castLE hc t, hst, b, ?_, ?_⟩
  · intro i hi
    rw [← himage] at hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact hb j ▸ ha j hj
  · rw [← himage, Finset.sum_map]
    simpa only [Fin.castLEEmb_apply, hb] using hsum

end MetaMathlibExt
