/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.Combinatorics.DisjunctiveRado
public import MathlibExt.Combinatorics.DisjunctiveRadoMultiples
public import MathlibExt.Combinatorics.DisjunctiveRadoParity
public import MathlibExt.Combinatorics.DisjunctiveRadoSingleton
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-color disjunctive Rado numbers

Proofs of Theorems 3 and 6 from Srashti Dwivedi and Amitabha Tripathi, "On the Two-Color
Disjunctive Rado Number for the Equations `∑_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c_j`, `j = 1, 2`",
*INTEGERS* 25 (2025), Article A108.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.DisjunctiveRadoWanted

/-! ### Basic avoidance helpers -/

private lemma bool_eq_not_of_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) : b₁ = !b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

private lemma bool_eq_of_not_eq_not {b₁ b₂ : Bool} (h : !b₁ = !b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

/-- A 2-coloring `col` avoids monochromatic solutions to
`∑_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c` on `[1, R]`. -/
private def avoids (m a : ℕ) (c : ℤ) (R : ℕ) (col : ℕ → Bool) : Prop :=
  ∀ (x : Fin (m - 2) → ℕ) (y z : ℕ),
    (∀ i, 1 ≤ x i ∧ x i ≤ R) → 1 ≤ y ∧ y ≤ R → 1 ≤ z ∧ z ≤ R →
    (∀ i, col (x i) = col y) →
    (∑ i, (x i : ℤ)) + (a : ℤ) * y - z = c →
    col z ≠ col y

private lemma avoids_neg_col {m a : ℕ} {c : ℤ} {R : ℕ} {col : ℕ → Bool}
    (h : avoids m a c R col) : avoids m a c R (fun n => !col n) := by
  intro x y z hx hy hz hxy he hcz
  exact h x y z hx hy hz (fun i => bool_eq_of_not_eq_not (by simpa using hxy i)) he
    (bool_eq_of_not_eq_not (by simpa using hcz))

private lemma not_radoGood_iff_exists_avoids {m a : ℕ} {cs : Finset ℤ} {R : ℕ} :
    ¬ radoGood m a cs R ↔ ∃ col : ℕ → Bool, col 1 = true ∧ ∀ c ∈ cs, avoids m a c R col := by
  constructor
  · intro h
    simp only [radoGood, not_forall, not_exists, not_and] at h
    obtain ⟨col, hcol⟩ := h
    have hav : ∀ c ∈ cs, avoids m a c R col := by
      intro c hc x y z hx hy hz hxy he hcz
      exact hcol c hc x y z (fun i => Finset.mem_Icc.mpr (hx i)) (Finset.mem_Icc.mpr hy)
        (Finset.mem_Icc.mpr hz) hxy hcz he
    cases h1 : col 1
    · exact ⟨fun n => !col n, by simp [h1], fun c hc => avoids_neg_col (hav c hc)⟩
    · exact ⟨col, h1, hav⟩
  · rintro ⟨col, _, hav⟩ hgood
    obtain ⟨c, hc, x, y, z, hx, hy, hz, hxy, hcz, he⟩ := hgood col
    exact hav c hc x y z (fun i => Finset.mem_Icc.mp (hx i)) (Finset.mem_Icc.mp hy)
      (Finset.mem_Icc.mp hz) hxy he hcz

private lemma avoids_of_mono_all {m a : ℕ} {c : ℤ} {R : ℕ} {col : ℕ → Bool}
    (hav : avoids m a c R col) (x y z : ℕ)
    (hx : 1 ≤ x ∧ x ≤ R) (hy : 1 ≤ y ∧ y ≤ R) (hz : 1 ≤ z ∧ z ≤ R)
    (hcol : col x = col y) (he : ((m - 2 : ℕ) : ℤ) * x + (a : ℤ) * y - z = c) :
    col z = !col y :=
  bool_eq_not_of_ne <| hav (fun _ => x) y z (fun _ => hx) hy hz (fun _ => hcol) (by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using he)

private lemma avoids_one {m a : ℕ} {c : ℤ} {R : ℕ} {col : ℕ → Bool}
    (hm : 3 ≤ m) (hav : avoids m a c R col) (u x y z : ℕ)
    (hu : 1 ≤ u ∧ u ≤ R) (hx : 1 ≤ x ∧ x ≤ R) (hy : 1 ≤ y ∧ y ≤ R) (hz : 1 ≤ z ∧ z ≤ R)
    (hcu : col u = col y) (hcx : col x = col y)
    (he : (u : ℤ) + ((m - 3 : ℕ) : ℤ) * x + (a : ℤ) * y - z = c) :
    col z = !col y := by
  let i0 : Fin (m - 2) := ⟨0, by omega⟩
  let f : Fin (m - 2) → ℕ := fun i => if i = i0 then u else x
  have hsum : (∑ i : Fin (m - 2), (f i : ℤ)) = (u : ℤ) + ((m - 3 : ℕ) : ℤ) * x := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin (m - 2) => (f i : ℤ))
      (Finset.mem_univ i0)
    rw [← hsplit]
    have hfirst : (f i0 : ℤ) = (u : ℤ) := by simp [f]
    have hrest : ∑ i ∈ Finset.univ.erase i0, (f i : ℤ) = ((m - 3 : ℕ) : ℤ) * x := by
      have hcongr : ∑ i ∈ Finset.univ.erase i0, (f i : ℤ) =
          ∑ _i ∈ Finset.univ.erase i0, (x : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [f, (Finset.mem_erase.mp hi).1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcard : m - 2 - 1 = m - 3 := by omega
      rw [hcard]
    rw [hfirst, hrest]
  exact bool_eq_not_of_ne <| hav f y z
    (fun i => by dsimp [f]; split_ifs <;> assumption)
    hy hz
    (fun i => by dsimp [f]; split_ifs <;> assumption)
    (by rw [hsum]; exact he)

private lemma avoids_two {m a : ℕ} {c : ℤ} {R : ℕ} {col : ℕ → Bool}
    (hm : 4 ≤ m) (hav : avoids m a c R col) (u v x y z : ℕ)
    (hu : 1 ≤ u ∧ u ≤ R) (hv : 1 ≤ v ∧ v ≤ R) (hx : 1 ≤ x ∧ x ≤ R)
    (hy : 1 ≤ y ∧ y ≤ R) (hz : 1 ≤ z ∧ z ≤ R)
    (hcu : col u = col y) (hcv : col v = col y) (hcx : col x = col y)
    (he : (u : ℤ) + v + ((m - 4 : ℕ) : ℤ) * x + (a : ℤ) * y - z = c) :
    col z = !col y := by
  let i0 : Fin (m - 2) := ⟨0, by omega⟩
  let i1 : Fin (m - 2) := ⟨1, by omega⟩
  let f : Fin (m - 2) → ℕ := fun i => if i = i0 then u else if i = i1 then v else x
  have hi01 : i1 ≠ i0 := by
    intro h
    have hv' := congrArg Fin.val h
    simp [i0, i1] at hv'
  have hsum : (∑ i : Fin (m - 2), (f i : ℤ)) = (u : ℤ) + v + ((m - 4 : ℕ) : ℤ) * x := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin (m - 2) => (f i : ℤ))
      (Finset.mem_univ i0)
    have hi1mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i1⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase i0)
      (fun i : Fin (m - 2) => (f i : ℤ)) hi1mem
    rw [← h1, ← h2]
    have hf0 : (f i0 : ℤ) = (u : ℤ) := by simp [f]
    have hf1 : (f i1 : ℤ) = (v : ℤ) := by simp [f, hi01]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (f i : ℤ) =
        ((m - 4 : ℕ) : ℤ) * x := by
      have hcongr : ∑ i ∈ (Finset.univ.erase i0).erase i1, (f i : ℤ) =
          ∑ _i ∈ (Finset.univ.erase i0).erase i1, (x : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [f, hne0, hne1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hi1mem,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcard : m - 2 - 1 - 1 = m - 4 := by omega
      rw [hcard]
    rw [hf0, hf1, hrest]; ring
  exact bool_eq_not_of_ne <| hav f y z
    (fun i => by dsimp [f]; split_ifs <;> assumption)
    hy hz
    (fun i => by dsimp [f]; split_ifs <;> assumption)
    (by rw [hsum]; exact he)

/-- Interval forcing via `exists_bounded_rep`: if `[lo, hi]` is monochromatic of color `b`
with `hi - lo ≥ a - 1`, then every `z ∈ [1, R]` in the image interval has color `!b`. -/
private lemma avoids_interval {m a : ℕ} {c : ℤ} {R : ℕ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hm : 3 ≤ m) (hav : avoids m a c R col)
    {lo hi : ℕ} {b : Bool} (hlo : 1 ≤ lo) (hhi : hi ≤ R) (hlen : a - 1 ≤ hi - lo)
    (hmono : ∀ t, lo ≤ t → t ≤ hi → col t = b)
    {z : ℕ} (hz : 1 ≤ z ∧ z ≤ R)
    (hzlo : ((m - 2 : ℕ) : ℤ) * lo + (a : ℤ) * lo - c ≤ z)
    (hzhi : (z : ℤ) ≤ ((m - 2 : ℕ) : ℤ) * hi + (a : ℤ) * hi - c) :
    col z = !b := by
  let lam := hi - lo
  let N := (z - (((m - 2 : ℕ) : ℤ) * lo + (a : ℤ) * lo - c)).toNat
  have hN_cast : (N : ℤ) = (z : ℤ) - (((m - 2 : ℕ) : ℤ) * lo + (a : ℤ) * lo - c) :=
    Int.toNat_of_nonneg (by linarith)
  have hN_le : N ≤ lam * (a + (m - 2)) := by
    have h1 : (N : ℤ) ≤ (lam : ℤ) * ((a : ℤ) + ((m - 2 : ℕ) : ℤ)) := by
      have hlam_cast : (lam : ℤ) = (hi : ℤ) - (lo : ℤ) := by dsimp [lam]; omega
      rw [hN_cast, hlam_cast]
      linarith
    exact_mod_cast h1
  obtain ⟨x, y, hx, hy, hsum⟩ :=
    exists_bounded_rep a lam (m - 2) N ha (by omega) hlen hN_le
  let xf : Fin (m - 2) → ℕ := fun i => lo + x i.val
  let y' := lo + y
  have hxf_mem : ∀ i, 1 ≤ xf i ∧ xf i ≤ R := fun i => by
    have hxi := hx i.val i.isLt
    dsimp [xf, lam] at *; omega
  have hy'_mem : 1 ≤ y' ∧ y' ≤ R := by dsimp [y', lam] at *; omega
  have hxf_col : ∀ i, col (xf i) = b := fun i =>
    hmono (xf i) (Nat.le_add_right _ _) (by have := hx i.val i.isLt; dsimp [xf, lam] at *; omega)
  have hy'_col : col y' = b :=
    hmono y' (Nat.le_add_right _ _) (by dsimp [y', lam] at *; omega)
  have hsum_fin : ∑ i : Fin (m - 2), x i.val = ∑ i ∈ Finset.range (m - 2), x i :=
    Fin.sum_univ_eq_sum_range x (m - 2)
  have hsum_xf : (∑ i : Fin (m - 2), (xf i : ℤ)) =
      ((m - 2 : ℕ) : ℤ) * lo + ((∑ i ∈ Finset.range (m - 2), x i : ℕ) : ℤ) := by
    calc ∑ i : Fin (m - 2), (xf i : ℤ)
        = ∑ i : Fin (m - 2), ((lo : ℤ) + (x i.val : ℤ)) := by
          apply Finset.sum_congr rfl; intro i _; simp [xf]
      _ = ∑ _i : Fin (m - 2), (lo : ℤ) + ∑ i : Fin (m - 2), (x i.val : ℤ) :=
          Finset.sum_add_distrib
      _ = ((m - 2 : ℕ) : ℤ) * lo + ((∑ i : Fin (m - 2), x i.val : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1; push_cast; rfl
      _ = _ := by rw [hsum_fin]
  have heq : (∑ i : Fin (m - 2), (xf i : ℤ)) + (a : ℤ) * y' - z = c := by
    have hsum_int : ((∑ i ∈ Finset.range (m - 2), x i : ℕ) : ℤ) + (a : ℤ) * y = (N : ℤ) := by
      exact_mod_cast hsum
    have hy'_cast : (y' : ℤ) = (lo : ℤ) + (y : ℤ) := by simp [y']
    rw [hsum_xf, hy'_cast]
    linarith [hN_cast, hsum_int]
  have hne := hav xf y' z hxf_mem hy'_mem hz (fun i => by rw [hxf_col i, hy'_col]) heq
  rw [hy'_col] at hne
  exact bool_eq_not_of_ne hne

/-- Single-variable shift interval forcing: if `[lo, hi]` and `s` all have color `b`,
then every `z ∈ [1, R]` in `[lo + a' * s - c, hi + a' * s - c]` has color `!b`. -/
private lemma avoids_one_interval {m a : ℕ} {c : ℤ} {R : ℕ} {col : ℕ → Bool}
    (hm : 3 ≤ m) (hav : avoids m a c R col)
    {lo hi s : ℕ} {b : Bool} (hlo : 1 ≤ lo) (hhi : hi ≤ R) (hs : 1 ≤ s ∧ s ≤ R)
    (hmono : ∀ t, lo ≤ t → t ≤ hi → col t = b) (hcs : col s = b)
    {z : ℕ} (hz : 1 ≤ z ∧ z ≤ R)
    (hzlo : (lo : ℤ) + ((m - 3 : ℕ) : ℤ) * s + (a : ℤ) * s - c ≤ z)
    (hzhi : (z : ℤ) ≤ (hi : ℤ) + ((m - 3 : ℕ) : ℤ) * s + (a : ℤ) * s - c) :
    col z = !b := by
  let u := (z - (((m - 3 : ℕ) : ℤ) * s + (a : ℤ) * s - c)).toNat
  have hu_cast : (u : ℤ) = (z : ℤ) - (((m - 3 : ℕ) : ℤ) * s + (a : ℤ) * s - c) :=
    Int.toNat_of_nonneg (by linarith)
  have hu_lo : lo ≤ u := by omega
  have hu_hi : u ≤ hi := by omega
  have hcu : col u = col s := by rw [hmono u hu_lo hu_hi, hcs]
  have hres := avoids_one hm hav u s s z ⟨by omega, by omega⟩ hs hs hz hcu rfl (by linarith)
  rwa [hcs] at hres

/-! ### Lower-bound colorings -/

/-- The 3-block coloring `Red = [1, K] ∪ [(ap + 2) * K + 1, R]`, `Blue = [K + 1, (ap + 2) * K]`
avoids `c₂` on `[1, R]` whenever `c₁ - ap ≤ c₂ ≤ c₁` and `R ≤ (ap + 3) * K`. -/
private lemma avoids_three_block_gen {m a : ℕ} {c₁ c₂ : ℤ} {K R : ℕ}
    (ha : 3 ≤ a) (hm : 3 ≤ m)
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c₁) (hKpos : 1 ≤ K)
    (hc2_lo : c₁ - ((a : ℤ) + m - 3) ≤ c₂) (hc2_hi : c₂ ≤ c₁)
    (hR : R ≤ (a + m - 3 + 3) * K) :
    avoids m a c₂ R (fun n => decide (n ≤ K ∨ (a + m - 3 + 2) * K < n)) := by
  set ap := a + m - 3
  have hap_ge : 3 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = (a : ℤ) + m - 3 := by omega
  have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) + 1 := by omega
  have hap0 : ((m - 3 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) := by omega
  intro x y z hx hy hz hxy he hcz
  set col : ℕ → Bool := fun n => decide (n ≤ K ∨ (ap + 2) * K < n)
  have hsum_bounds : ∀ lo hi : ℕ, (∀ i, lo ≤ x i ∧ x i ≤ hi) →
      ((m - 2 : ℕ) : ℤ) * lo ≤ ∑ i : Fin (m - 2), (x i : ℤ) ∧
      ∑ i : Fin (m - 2), (x i : ℤ) ≤ ((m - 2 : ℕ) : ℤ) * hi := by
    intro lo hi h
    constructor
    · calc ((m - 2 : ℕ) : ℤ) * lo
          = ∑ _i : Fin (m - 2), (lo : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin (m - 2), (x i : ℤ) :=
            Finset.sum_le_sum (fun i _ => by exact_mod_cast (h i).1)
    · calc ∑ i : Fin (m - 2), (x i : ℤ)
          ≤ ∑ _i : Fin (m - 2), (hi : ℤ) :=
            Finset.sum_le_sum (fun i _ => by exact_mod_cast (h i).2)
        _ = ((m - 2 : ℕ) : ℤ) * hi := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases hcy : col y
  · -- Blue: all variables in [K + 1, (ap + 2) * K]
    have hy_lo : (K : ℤ) + 1 ≤ y := by
      have : ¬ (y ≤ K ∨ (ap + 2) * K < y) := by simpa [col] using hcy
      omega
    have hx_lo : ∀ i, K + 1 ≤ x i := fun i => by
      have hci : col (x i) = false := by rw [hxy i, hcy]
      have : ¬ (x i ≤ K ∨ (ap + 2) * K < x i) := by simpa [col] using hci
      omega
    have hz_hi : (z : ℤ) ≤ ((ap : ℤ) + 2) * K := by
      have hci : col z = false := by rw [hcz, hcy]
      have : ¬ (z ≤ K ∨ (ap + 2) * K < z) := by simpa [col] using hci
      have hle : z ≤ (ap + 2) * K := by omega
      have hcast : (z : ℤ) ≤ (((ap + 2) * K : ℕ) : ℤ) := by exact_mod_cast hle
      push_cast at hcast; linarith
    have hsb := (hsum_bounds (K + 1) R (fun i => ⟨hx_lo i, (hx i).2⟩)).1
    push_cast at hsb
    nlinarith
  · -- Red: every variable is ≤ K or > (ap + 2) * K
    by_cases hall : (∀ i, x i ≤ K) ∧ y ≤ K
    · have hsb := hsum_bounds 1 K (fun i => ⟨(hx i).1, hall.1 i⟩)
      have hy1 : (1 : ℤ) ≤ y := by exact_mod_cast hy.1
      have hyK : (y : ℤ) ≤ K := by exact_mod_cast hall.2
      have hcz' : col z = true := by rw [hcz, hcy]
      have hz_or : z ≤ K ∨ (ap + 2) * K < z := by simpa [col] using hcz'
      rcases hz_or with h1 | h2
      · have hzK : (z : ℤ) ≤ K := by exact_mod_cast h1
        push_cast at hsb; nlinarith
      · have hzgt : ((ap : ℤ) + 2) * K < z := by
          have hcast : (((ap + 2) * K : ℕ) : ℤ) < (z : ℤ) := by exact_mod_cast h2
          push_cast at hcast; linarith
        nlinarith
    · -- At least one variable exceeds (ap + 2) * K, forcing z > (ap + 3) * K ≥ R
      have hzR : (z : ℤ) ≤ ((ap : ℤ) + 3) * K := by
        have hcast : (z : ℤ) ≤ (((ap + 3) * K : ℕ) : ℤ) := by exact_mod_cast hz.2.trans hR
        push_cast at hcast; linarith
      have hy1 : (1 : ℤ) ≤ y := by exact_mod_cast hy.1
      by_cases hyK : y ≤ K
      · have hex : ∃ i, ¬ x i ≤ K := by
          by_contra h; push Not at h; exact hall ⟨h, hyK⟩
        obtain ⟨i0, hi0⟩ := hex
        have hci0 : col (x i0) = true := by rw [hxy i0, hcy]
        have hi0_gt : ((ap : ℤ) + 2) * K + 1 ≤ x i0 := by
          have : x i0 ≤ K ∨ (ap + 2) * K < x i0 := by simpa [col] using hci0
          have hlt : (ap + 2) * K < x i0 := by omega
          have hcast : (((ap + 2) * K : ℕ) : ℤ) < (x i0 : ℤ) := by exact_mod_cast hlt
          push_cast at hcast; linarith
        have hsum_ge : ((ap : ℤ) + 2) * K + 1 + ((m - 3 : ℕ) : ℤ) ≤
            ∑ i : Fin (m - 2), (x i : ℤ) := by
          have hsp := Finset.add_sum_erase Finset.univ (fun i : Fin (m - 2) => (x i : ℤ))
            (Finset.mem_univ i0)
          rw [← hsp]
          have hrest : ((m - 3 : ℕ) : ℤ) ≤ ∑ i ∈ Finset.univ.erase i0, (x i : ℤ) := by
            calc ((m - 3 : ℕ) : ℤ)
                = ∑ _i ∈ Finset.univ.erase i0, (1 : ℤ) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                  have : m - 2 - 1 = m - 3 := by omega
                  rw [this]
              _ ≤ ∑ i ∈ Finset.univ.erase i0, (x i : ℤ) :=
                  Finset.sum_le_sum (fun i _ => by exact_mod_cast (hx i).1)
          linarith
        nlinarith
      · have hy_gt : ((ap : ℤ) + 2) * K + 1 ≤ y := by
          have : y ≤ K ∨ (ap + 2) * K < y := by simpa [col] using hcy
          have hlt : (ap + 2) * K < y := by omega
          have hcast : (((ap + 2) * K : ℕ) : ℤ) < (y : ℤ) := by exact_mod_cast hlt
          push_cast at hcast; linarith
        have hsb := (hsum_bounds 1 R (fun i => hx i)).1
        push_cast at hsb
        nlinarith

/-- Any coloring avoids `c` on `[1, R]` when `R < a' + 1 - c` (no solutions exist at all). -/
private lemma avoids_of_lt_min {m a : ℕ} {c : ℤ} {R : ℕ} {col : ℕ → Bool}
    (hm : 3 ≤ m) (hR : (R : ℤ) < (a : ℤ) + m - 3 + 1 - c) :
    avoids m a c R col := by
  intro x y z hx hy hz _ he _
  have hsum : ((m - 2 : ℕ) : ℤ) ≤ ∑ i : Fin (m - 2), (x i : ℤ) := by
    calc ((m - 2 : ℕ) : ℤ)
        = ∑ _i : Fin (m - 2), (1 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin (m - 2), (x i : ℤ) :=
          Finset.sum_le_sum (fun i _ => by exact_mod_cast (hx i).1)
  have hap : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = (a : ℤ) + m - 3 + 1 := by omega
  have hzR : (z : ℤ) ≤ (R : ℤ) := by exact_mod_cast hz.2
  have hy1 : (1 : ℤ) ≤ y := by exact_mod_cast hy.1
  nlinarith

/-- The 2-block coloring `Red = [1, K]`, `Blue = [K + 1, (ap + 2) * K]` avoids any `c₂ ≤ c₁`
on `[1, (ap + 2) * K]`. -/
private lemma avoids_two_block {m a : ℕ} {c₁ c₂ : ℤ} {K : ℕ}
    (ha : 3 ≤ a) (hm : 3 ≤ m)
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c₁) (hc2 : c₂ ≤ c₁) :
    avoids m a c₂ ((a + m - 3 + 2) * K) (fun n => decide (n ≤ K)) := by
  set ap := a + m - 3
  have hap_cast : (ap : ℤ) = (a : ℤ) + m - 3 := by omega
  have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) + 1 := by omega
  intro x y z hx hy hz hxy he hcz
  cases hcy : decide (y ≤ K)
  · have hy_lo : (K : ℤ) + 1 ≤ y := by
      have : ¬ y ≤ K := by simpa using hcy
      omega
    have hx_lo : ∀ i, K + 1 ≤ x i := fun i => by
      have : decide (x i ≤ K) = false := by simpa [hcy] using hxy i
      have : ¬ x i ≤ K := by simpa using this
      omega
    have hsum : ((m - 2 : ℕ) : ℤ) * ((K : ℤ) + 1) ≤ ∑ i : Fin (m - 2), (x i : ℤ) := by
      calc ((m - 2 : ℕ) : ℤ) * ((K : ℤ) + 1)
          = ∑ _i : Fin (m - 2), ((K + 1 : ℕ) : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ∑ i : Fin (m - 2), (x i : ℤ) :=
            Finset.sum_le_sum (fun i _ => by exact_mod_cast hx_lo i)
    have hzR : (z : ℤ) ≤ ((ap : ℤ) + 2) * K := by
      have hcast : (z : ℤ) ≤ (((ap + 2) * K : ℕ) : ℤ) := by exact_mod_cast hz.2
      push_cast at hcast; linarith
    nlinarith
  · have hz_le : (z : ℤ) ≤ K := by
      have : decide (z ≤ K) = true := by simpa [hcy] using hcz
      have : z ≤ K := by simpa using this
      exact_mod_cast this
    have hsum : ((m - 2 : ℕ) : ℤ) ≤ ∑ i : Fin (m - 2), (x i : ℤ) := by
      calc ((m - 2 : ℕ) : ℤ)
          = ∑ _i : Fin (m - 2), (1 : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i : Fin (m - 2), (x i : ℤ) :=
            Finset.sum_le_sum (fun i _ => by exact_mod_cast (hx i).1)
    have hy1 : (1 : ℤ) ≤ y := by exact_mod_cast hy.1
    nlinarith

/-! ### Monochromatic `[1, K]` upper-bound contradictions -/

private lemma mono_contradiction_single {m a : ℕ} {c : ℤ} {K : ℕ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hm : 3 ≤ m)
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c) (hKa : a ≤ K)
    (hav : avoids m a c ((a + m - 3 + 3) * K + 1) col)
    (hmono : ∀ t, 1 ≤ t → t ≤ K → col t = true) : False := by
  set ap := a + m - 3
  set R := (ap + 3) * K + 1
  have hap_ge : 3 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = (a : ℤ) + m - 3 := by omega
  have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) + 1 := by omega
  have hap0 : ((m - 3 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) := by omega
  have hblue : ∀ t, K + 1 ≤ t → t ≤ (ap + 2) * K - ap → col t = false := by
    intro t ht1 ht2
    have hlo : ((m - 2 : ℕ) : ℤ) * (1 : ℕ) + (a : ℤ) * (1 : ℕ) - c ≤ t := by
      push_cast; nlinarith
    have hhi : (t : ℤ) ≤ ((m - 2 : ℕ) : ℤ) * K + (a : ℤ) * K - c := by
      have hle : ap ≤ (ap + 2) * K := by nlinarith
      have hcast : (((ap + 2) * K - ap : ℕ) : ℤ) = ((ap : ℤ) + 2) * K - ap := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have ht2' : (t : ℤ) ≤ (((ap + 2) * K - ap : ℕ) : ℤ) := by exact_mod_cast ht2
      nlinarith
    have hhi_R_le : (ap + 2) * K - ap ≤ R := by
      have h1 : (ap + 2) * K - ap ≤ (ap + 2) * K := Nat.sub_le _ _
      have h2 : (ap + 2) * K ≤ (ap + 3) * K := Nat.mul_le_mul_right K (by omega)
      dsimp [R]; omega
    have := avoids_interval ha hm hav le_rfl (by dsimp [R]; nlinarith) (by omega) hmono
      ⟨by omega, by omega⟩ hlo hhi
    simpa using this
  have hhi_blue : K + 1 ≤ (ap + 2) * K - ap := by
    have : ap + K + 1 ≤ (ap + 2) * K := by nlinarith
    omega
  have hB0 : col (K + 1) = false := hblue (K + 1) le_rfl hhi_blue
  have hU_red : col ((ap + 2) * K + 1) = true := by
    have h := avoids_of_mono_all hav (K + 1) (K + 1) ((ap + 2) * K + 1)
      ⟨by omega, by dsimp [R]; nlinarith⟩ ⟨by omega, by dsimp [R]; nlinarith⟩
      ⟨by omega, by dsimp [R]; nlinarith⟩ rfl (by push_cast; nlinarith)
    rw [hB0] at h; simpa using h
  have h1_red : col 1 = true := hmono 1 le_rfl (by omega)
  have hR_blue : col R = false := by
    have h := avoids_one hm hav ((ap + 2) * K + 1) 1 1 R
      ⟨by omega, by dsimp [R]; nlinarith⟩ ⟨le_rfl, by dsimp [R]; nlinarith⟩
      ⟨le_rfl, by dsimp [R]; nlinarith⟩ ⟨by omega, le_rfl⟩ (by rw [hU_red, h1_red]) rfl (by
        dsimp [R]; nlinarith)
    rw [h1_red] at h; simpa using h
  have hR_red : col R = true := by
    have hhi_le : (ap + 2) * K - ap ≤ R := by
      have h1 : (ap + 2) * K - ap ≤ (ap + 2) * K := Nat.sub_le _ _
      have h2 : (ap + 2) * K ≤ (ap + 3) * K := Nat.mul_le_mul_right K (by omega)
      dsimp [R]; omega
    have hlen : a - 1 ≤ ((ap + 2) * K - ap) - (K + 1) := by
      have : ap + K + a ≤ (ap + 2) * K := by nlinarith
      omega
    have hlo_R : ((m - 2 : ℕ) : ℤ) * ((K + 1 : ℕ) : ℤ) + (a : ℤ) * ((K + 1 : ℕ) : ℤ) - c ≤
        (R : ℤ) := by dsimp [R]; nlinarith
    have hhi_R : (R : ℤ) ≤
        ((m - 2 : ℕ) : ℤ) * (((ap + 2) * K - ap : ℕ) : ℤ) +
        (a : ℤ) * (((ap + 2) * K - ap : ℕ) : ℤ) - c := by
      have hle : ap ≤ (ap + 2) * K := by nlinarith
      have hcast : (((ap + 2) * K - ap : ℕ) : ℤ) = ((ap : ℤ) + 2) * K - ap := by
        rw [Nat.cast_sub hle]; push_cast; ring
      dsimp [R]; rw [hcast]; nlinarith
    have := avoids_interval ha hm hav (by omega) hhi_le hlen hblue ⟨by omega, le_rfl⟩ hlo_R hhi_R
    simpa using this
  rw [hR_blue] at hR_red
  exact Bool.false_ne_true hR_red

private lemma mono_contradiction_4b {m a : ℕ} {c₁ c₂ : ℤ} {K : ℕ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hm : 4 ≤ m)
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c₁) (hKa : a ≤ K)
    (hc2_lo : ((a : ℤ) + m - 3 + 2) * c₁ - ((a : ℤ) + m - 3) * ((a : ℤ) + m - 3 + 1) ≤ c₂)
    (hc2_hi : c₂ < c₁ - ((a : ℤ) + m - 3))
    (hav1 : avoids m a c₁ ((a + m - 3 + 2) * K + 1) col)
    (hav2 : avoids m a c₂ ((a + m - 3 + 2) * K + 1) col)
    (hmono : ∀ t, 1 ≤ t → t ≤ K → col t = true) : False := by
  set ap := a + m - 3
  set R := (ap + 2) * K + 1
  have hap_ge : 4 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = (a : ℤ) + m - 3 := by omega
  have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) + 1 := by omega
  have h1_red : col 1 = true := hmono 1 le_rfl (by omega)
  have hB0 : col (K + 1) = false := by
    have h := avoids_of_mono_all hav1 1 1 (K + 1) ⟨le_rfl, by dsimp [R]; nlinarith⟩
      ⟨le_rfl, by dsimp [R]; nlinarith⟩ ⟨by omega, by dsimp [R]; nlinarith⟩ rfl (by
        push_cast; nlinarith)
    rw [h1_red] at h; simpa using h
  have hR_red : col R = true := by
    have h := avoids_of_mono_all hav1 (K + 1) (K + 1) R ⟨by omega, by dsimp [R]; nlinarith⟩
      ⟨by omega, by dsimp [R]; nlinarith⟩ ⟨by omega, le_rfl⟩ rfl (by
        dsimp [R]; nlinarith)
    rw [hB0] at h; simpa using h
  have hR_blue : col R = false := by
    have hlo : ((m - 2 : ℕ) : ℤ) * (1 : ℕ) + (a : ℤ) * (1 : ℕ) - c₂ ≤ (R : ℤ) := by
      dsimp [R]; nlinarith
    have hhi : (R : ℤ) ≤ ((m - 2 : ℕ) : ℤ) * K + (a : ℤ) * K - c₂ := by
      dsimp [R]; nlinarith
    have := avoids_interval ha (by omega) hav2 le_rfl (by dsimp [R]; nlinarith) (by omega) hmono
      ⟨by omega, le_rfl⟩ hlo hhi
    simpa using this
  rw [hR_red] at hR_blue
  exact Bool.false_ne_true hR_blue.symm

private lemma mono_contradiction_4c {m a : ℕ} {c₁ c₂ : ℤ} {K R : ℕ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hm : 4 ≤ m)
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c₁) (hKa : a ≤ K)
    (hR : (R : ℤ) = (a : ℤ) + m - 3 - c₂ + 1)
    (hc2_lo : ((a : ℤ) + m - 3 + 3) * c₁ - ((a : ℤ) + m - 3) * ((a : ℤ) + m - 3 + 2) < c₂)
    (hc2_hi : c₂ < ((a : ℤ) + m - 3 + 2) * c₁ - ((a : ℤ) + m - 3) * ((a : ℤ) + m - 3 + 1))
    (hav1 : avoids m a c₁ R col) (hav2 : avoids m a c₂ R col)
    (hmono : ∀ t, 1 ≤ t → t ≤ K → col t = true) : False := by
  set ap := a + m - 3
  have hap_ge : 4 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = (a : ℤ) + m - 3 := by omega
  have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) + 1 := by omega
  have hR_lo : (ap + 2) * K + 2 ≤ R := by
    have h1 : (((ap + 2) * K + 2 : ℕ) : ℤ) ≤ (R : ℤ) := by push_cast; nlinarith
    exact_mod_cast h1
  have hR_hi : R ≤ (ap + 3) * K := by
    have h1 : (R : ℤ) ≤ (((ap + 3) * K : ℕ) : ℤ) := by push_cast; nlinarith
    exact_mod_cast h1
  have h1_red : col 1 = true := hmono 1 le_rfl (by omega)
  have hR_blue : col R = false := by
    have h := avoids_of_mono_all hav2 1 1 R ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
      ⟨by omega, le_rfl⟩ rfl (by push_cast; nlinarith)
    rw [h1_red] at h; simpa using h
  have hblue : ∀ t, K + 1 ≤ t → t ≤ (ap + 2) * K - ap → col t = false := by
    intro t ht1 ht2
    have hlo : ((m - 2 : ℕ) : ℤ) * (1 : ℕ) + (a : ℤ) * (1 : ℕ) - c₁ ≤ t := by
      push_cast; nlinarith
    have hhi : (t : ℤ) ≤ ((m - 2 : ℕ) : ℤ) * K + (a : ℤ) * K - c₁ := by
      have hle : ap ≤ (ap + 2) * K := by nlinarith
      have hcast : (((ap + 2) * K - ap : ℕ) : ℤ) = ((ap : ℤ) + 2) * K - ap := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have ht2' : (t : ℤ) ≤ (((ap + 2) * K - ap : ℕ) : ℤ) := by exact_mod_cast ht2
      nlinarith
    have := avoids_interval ha (by omega) hav1 le_rfl (by nlinarith) (by omega) hmono
      ⟨by omega, by omega⟩ hlo hhi
    simpa using this
  have hR_red : col R = true := by
    have hhi_le : (ap + 2) * K - ap ≤ R := by omega
    have hlen : a - 1 ≤ ((ap + 2) * K - ap) - (K + 1) := by
      have : ap + K + a ≤ (ap + 2) * K := by nlinarith
      omega
    have hlo_R : ((m - 2 : ℕ) : ℤ) * ((K + 1 : ℕ) : ℤ) + (a : ℤ) * ((K + 1 : ℕ) : ℤ) - c₁ ≤
        (R : ℤ) := by
      have : (((ap + 2) * K + 2 : ℕ) : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR_lo
      push_cast at this ⊢; nlinarith
    have hhi_R : (R : ℤ) ≤
        ((m - 2 : ℕ) : ℤ) * (((ap + 2) * K - ap : ℕ) : ℤ) +
        (a : ℤ) * (((ap + 2) * K - ap : ℕ) : ℤ) - c₁ := by
      have hle : ap ≤ (ap + 2) * K := by nlinarith
      have hcast : (((ap + 2) * K - ap : ℕ) : ℤ) = ((ap : ℤ) + 2) * K - ap := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have : (R : ℤ) ≤ (((ap + 3) * K : ℕ) : ℤ) := by exact_mod_cast hR_hi
      rw [hcast]; push_cast at this ⊢; nlinarith
    have := avoids_interval ha (by omega) hav1 (by omega) hhi_le hlen hblue
      ⟨by omega, le_rfl⟩ hlo_R hhi_R
    simpa using this
  rw [hR_blue] at hR_red
  exact Bool.false_ne_true hR_red

/-! ### Non-monochromatic `[1, K]` upper bounds for `m ≥ 4` -/

/-- For `m ≥ 4` with `a % 2 = m % 2`, `1` Red and `2` Blue contradicts avoidance on any
`[1, R]` with `R ≥ (ap + 2) * K + 1` (assuming `c < -(ap + 3) * (a - 2)`). -/
private lemma m_ge_4_s_eq_2_contradiction {m a : ℕ} {c : ℤ} {K R : ℕ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hm : 4 ≤ m) (hpar : a % 2 = m % 2)
    (hc : c < -(((a : ℤ) + m - 3 + 3) * (a - 2)))
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c)
    (hR : (a + m - 3 + 2) * K + 1 ≤ R)
    (hav : avoids m a c R col)
    (h1 : col 1 = true) (h2 : col 2 = false) : False := by
  set ap := a + m - 3
  have hap_ge : 4 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = (a : ℤ) + m - 3 := by omega
  have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) + 1 := by omega
  have hap0 : ((m - 3 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) := by omega
  have hK_ge : ap + (ap + 3) * (a - 2) + 1 ≤ K := by
    have : ((ap + (ap + 3) * (a - 2) + 1 : ℕ) : ℤ) ≤ (K : ℤ) := by
      have : ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 2 := by omega
      push_cast; nlinarith
    exact_mod_cast this
  have hK_big : 2 * a + m ≤ K := by nlinarith
  have hR_ge : 6 * K + 1 ≤ R := by nlinarith
  have hB0 : col (K + 1) = false := by
    have h := avoids_of_mono_all hav 1 1 (K + 1) ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
      ⟨by omega, by omega⟩ rfl (by push_cast; linarith)
    rw [h1] at h; simpa using h
  have hR0 : col (K + ap + 2) = true := by
    have h := avoids_of_mono_all hav 2 2 (K + ap + 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ rfl (by push_cast; linarith)
    rw [h2] at h; simpa using h
  have hex : ∃ n, 1 ≤ n ∧ n ≤ K + ap + 2 ∧ col n ≠ decide (n % 2 = 1) := by
    by_cases hodd : (K + 1) % 2 = 1
    · exact ⟨K + 1, by omega, by omega, by simp [hB0, hodd]⟩
    · have heven : (K + ap + 2) % 2 = 0 := by omega
      exact ⟨K + ap + 2, by omega, le_rfl, by simp [hR0, heven]⟩
  classical
  let t := Nat.find hex
  have ht_spec : 1 ≤ t ∧ t ≤ K + ap + 2 ∧ col t ≠ decide (t % 2 = 1) := Nat.find_spec hex
  have ht_min : ∀ n, 1 ≤ n → n < t → col n = decide (n % 2 = 1) := by
    intro n hn1 hnt
    by_contra hne
    exact Nat.find_min hex hnt ⟨hn1, by omega, hne⟩
  have ht_ge3 : 3 ≤ t := by
    by_contra hlt
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with ht1 | ht2
    · exact ht_spec.2.2 (by rw [ht1]; simp [h1])
    · exact ht_spec.2.2 (by rw [ht2]; simp [h2])
  have ht_le : t ≤ K + ap + 2 := ht_spec.2.1
  by_cases ht_odd : t % 2 = 1
  · -- Case 1: t is ODD and Blue, t - 1 is EVEN and Blue
    have hct : col t = false := by
      have hne := ht_spec.2.2
      have hd : decide (t % 2 = 1) = true := by simp [ht_odd]
      rw [hd] at hne
      cases h : col t <;> simp_all
    have hct1 : col (t - 1) = false := by
      have := ht_min (t - 1) (by omega) (by omega)
      have hev : (t - 1) % 2 = 0 := by omega
      simpa [hev] using this
    let V0 := t - 1 + ap + K
    have hV0_le : V0 ≤ R := by dsimp [V0]; omega
    have hV0_red : col V0 = true := by
      have h := avoids_one (by omega) hav (t - 1) 2 2 V0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, hV0_le⟩ (by rw [hct1, h2]) rfl (by
          dsimp [V0]; linarith)
      rw [h2] at h; simpa using h
    let Z0 := V0 + K
    have hZ0_le : Z0 ≤ R := by dsimp [Z0, V0]; omega
    have hZ0_blue : col Z0 = false := by
      have h := avoids_one (by omega) hav V0 1 1 Z0 ⟨by omega, hV0_le⟩ ⟨le_rfl, by omega⟩
        ⟨le_rfl, by omega⟩ ⟨by omega, hZ0_le⟩ (by rw [hV0_red, h1]) rfl (by
          dsimp [Z0]; linarith)
      rw [h1] at h; simpa using h
    have hZ0_red : col Z0 = true := by
      have h := avoids_two hm hav t (K + 1) 2 2 Z0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hZ0_le⟩
        (by rw [hct, h2]) (by rw [hB0, h2]) rfl (by
          have h1' : ((m - 4 : ℕ) : ℤ) = ((m - 3 : ℕ) : ℤ) - 1 := by omega
          have h2' : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
          dsimp [Z0, V0]; linarith)
      rw [h2] at h; simpa using h
    rw [hZ0_blue] at hZ0_red
    exact Bool.false_ne_true hZ0_red
  · -- Case 2: t is EVEN (t ≥ 4) and Red, while 1, 3, t - 1 are Red and 2 is Blue
    have ht_ge4 : 4 ≤ t := by omega
    have hct : col t = true := by
      have hne := ht_spec.2.2
      have hd : decide (t % 2 = 1) = false := by simp [ht_odd]
      rw [hd] at hne
      cases h : col t <;> simp_all
    have h3 : col 3 = true := by
      have := ht_min 3 (by omega) (by omega); simpa using this
    have hct1 : col (t - 1) = true := by
      have := ht_min (t - 1) (by omega) (by omega)
      have hod : (t - 1) % 2 = 1 := by omega
      simpa [hod] using this
    let U := 2 * K + ap + 1
    have hU_le : U ≤ R := by dsimp [U]; omega
    have hU_red : col U = true := by
      have h := avoids_one (by omega) hav (K + 1) 2 2 U ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, hU_le⟩ (by rw [hB0, h2]) rfl (by
          dsimp [U]; linarith)
      rw [h2] at h; simpa using h
    let Z := 3 * K + 3 * a + m + t - 4
    have hZ_le : Z ≤ R := by dsimp [Z]; omega
    have hZ_cast : (Z : ℤ) = 3 * (K : ℤ) + 3 * a + m + t - 4 := by dsimp [Z]; omega
    have hZ_blue : col Z = false := by
      have h := avoids_two hm hav U (t - 1) 1 3 Z ⟨by omega, hU_le⟩ ⟨by omega, by omega⟩
        ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hZ_le⟩
        (by rw [hU_red, h3]) (by rw [hct1, h3]) (by rw [h1, h3]) (by
          have h1' : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
          have h2' : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
          dsimp [U]; linarith)
      rw [h3] at h; simpa using h
    let B1 := K + t
    have hB1_le : B1 ≤ R := by dsimp [B1]; omega
    have hB1_blue : col B1 = false := by
      have h := avoids_one (by omega) hav t 1 1 B1 ⟨by omega, by omega⟩ ⟨le_rfl, by omega⟩
        ⟨le_rfl, by omega⟩ ⟨by omega, hB1_le⟩ (by rw [hct, h1]) rfl (by
          dsimp [B1]; linarith)
      rw [h1] at h; simpa using h
    let B2 := K + 2 * a + 1
    have hB2_le : B2 ≤ R := by dsimp [B2]; omega
    have hB2_blue : col B2 = false := by
      have h := avoids_of_mono_all hav 1 3 B2 ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, hB2_le⟩ (by rw [h1, h3]) (by dsimp [B2]; linarith)
      rw [h3] at h; simpa using h
    have hZ_red : col Z = true := by
      have h := avoids_two hm hav B1 B2 2 2 Z ⟨by omega, hB1_le⟩ ⟨by omega, hB2_le⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hZ_le⟩
        (by rw [hB1_blue, h2]) (by rw [hB2_blue, h2]) rfl (by
          have h1' : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
          dsimp [B1, B2]; linarith)
      rw [h2] at h; simpa using h
    rw [hZ_blue] at hZ_red
    exact Bool.false_ne_true hZ_red

/-- For `m ≥ 4`, if `[1, s - 1]` is Red and `s` is Blue with `3 ≤ s` and
`3 * K + ap * (s - 1) + 1 ≤ R`, then `avoids m a c R col` is impossible. -/
private lemma m_ge_4_s_ge_3_contradiction {m a : ℕ} {c : ℤ} {K R s : ℕ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hm : 4 ≤ m)
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c) (hs3 : 3 ≤ s) (hsK : s ≤ K)
    (hZ_le : 3 * K + (a + m - 3) * (s - 1) + 1 ≤ R)
    (hav : avoids m a c R col)
    (hred : ∀ t, 1 ≤ t → t ≤ s - 1 → col t = true) (hblue_s : col s = false) : False := by
  set ap := a + m - 3
  have hap_ge : 4 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = (a : ℤ) + m - 3 := by omega
  have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) + 1 := by omega
  have hap0 : ((m - 3 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) := by omega
  have hapm : ((m - 4 : ℕ) : ℤ) + (a : ℤ) = (ap : ℤ) - 1 := by omega
  have h1 : col 1 = true := hred 1 le_rfl (by omega)
  have h2 : col 2 = true := hred 2 (by omega) (by omega)
  have hs1 : col (s - 1) = true := hred (s - 1) (by omega) le_rfl
  have hR_ge : 3 * K + 1 ≤ R := by omega
  have hB0 : col (K + 1) = false := by
    have h := avoids_of_mono_all hav 1 1 (K + 1) ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
      ⟨by omega, by omega⟩ rfl (by push_cast; linarith)
    rw [h1] at h; simpa using h
  have hB1 : col (K + s) = false := by
    have h := avoids_two hm hav (s - 1) 2 1 1 (K + s) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
      (by rw [hs1, h1]) (by rw [h2, h1]) rfl (by
        have : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
        push_cast; linarith)
    rw [h1] at h; simpa using h
  let U := 2 * K + ap * (s - 1) + 1
  have hU_le : U ≤ R := by dsimp [U]; omega
  have hU_red : col U = true := by
    have h := avoids_one (by omega) hav (K + 1) s s U ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, hU_le⟩ (by rw [hB0, hblue_s]) rfl (by
        have h2' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
        dsimp [U]; nlinarith)
    rw [hblue_s] at h; simpa using h
  let Z := 3 * K + ap * (s - 1) + 1
  have hZ_blue : col Z = false := by
    have h := avoids_one (by omega) hav U 1 1 Z ⟨by omega, hU_le⟩ ⟨le_rfl, by omega⟩
      ⟨le_rfl, by omega⟩ ⟨by omega, hZ_le⟩ (by rw [hU_red, h1]) rfl (by
        dsimp [Z, U]; linarith)
    rw [h1] at h; simpa using h
  have hZ_red : col Z = true := by
    have h := avoids_two hm hav (K + 1) (K + s) s s Z ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hZ_le⟩
      (by rw [hB0, hblue_s]) (by rw [hB1, hblue_s]) rfl (by
        have h2' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
        dsimp [Z]; nlinarith)
    rw [hblue_s] at h; simpa using h
  rw [hZ_blue] at hZ_red
  exact Bool.false_ne_true hZ_red

/-! ### Non-monochromatic `[1, K]` upper bounds for `m = 3` -/

/-- For `m = 3`, if `[1, s - 1]` is Red and `s` is Blue with `a + 1 ≤ s ≤ K`, contradiction. -/
private lemma m_eq_3_s_ge_a_succ {a : ℕ} {c : ℤ} {K s : ℕ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hK : (K : ℤ) = (a : ℤ) - c) (hs_lo : a + 1 ≤ s) (hs_hi : s ≤ K)
    (hav : avoids 3 a c ((a + 3) * K + 1) col)
    (hred : ∀ t, 1 ≤ t → t ≤ s - 1 → col t = true) (hblue_s : col s = false) : False := by
  set R := (a + 3) * K + 1
  have h1 : col 1 = true := hred 1 le_rfl (by omega)
  let hiB := (a + 1) * (s - 1) + K - a
  have hhiB_cast : (hiB : ℤ) = ((a : ℤ) + 1) * (s - 1 : ℕ) - c := by
    have hle : a ≤ (a + 1) * (s - 1) + K := by nlinarith
    dsimp [hiB]; rw [Nat.cast_sub hle]; push_cast; linarith
  have hhiB_le : hiB ≤ R := by
    have h1 : hiB ≤ (a + 1) * (s - 1) + K := Nat.sub_le _ _
    have h2 : (a + 1) * (s - 1) ≤ (a + 1) * K := Nat.mul_le_mul_left _ (by omega)
    dsimp [R]; nlinarith
  have hblue_IB : ∀ t, K + 1 ≤ t → t ≤ hiB → col t = false := by
    intro t ht1 ht2
    have hlo : ((3 - 2 : ℕ) : ℤ) * (1 : ℕ) + (a : ℤ) * (1 : ℕ) - c ≤ t := by push_cast; nlinarith
    have hhi : (t : ℤ) ≤ ((3 - 2 : ℕ) : ℤ) * (s - 1 : ℕ) + (a : ℤ) * (s - 1 : ℕ) - c := by
      have ht2' : (t : ℤ) ≤ (hiB : ℤ) := by exact_mod_cast ht2
      push_cast; linarith
    have hs1_le : s - 1 ≤ R := by
      have : s - 1 ≤ K := by omega
      dsimp [R]; nlinarith
    have := avoids_interval ha le_rfl hav le_rfl hs1_le (by omega) hred
      ⟨by omega, ht2.trans hhiB_le⟩ hlo hhi
    simpa using this
  let u0 := (a + 1) * s + K - a
  have hu0_cast : (u0 : ℤ) = ((a : ℤ) + 1) * s - c := by
    have hle : a ≤ (a + 1) * s + K := by nlinarith
    dsimp [u0]; rw [Nat.cast_sub hle]; push_cast; linarith
  have hu0_le : u0 ≤ R := by
    have h1 : u0 ≤ (a + 1) * s + K := Nat.sub_le _ _
    dsimp [R]; nlinarith
  have hu0_red : col u0 = true := by
    have h := avoids_of_mono_all hav s s u0 ⟨by omega, by dsimp [R]; nlinarith⟩
      ⟨by omega, by dsimp [R]; nlinarith⟩ ⟨by omega, hu0_le⟩ rfl (by push_cast; linarith)
    rw [hblue_s] at h; simpa using h
  let w := u0 + K
  have hw_le : w ≤ R := by
    have h1 : u0 ≤ (a + 1) * s + K := Nat.sub_le _ _
    dsimp [w, R]; nlinarith
  have hw_blue : col w = false := by
    have h := avoids_one le_rfl hav u0 1 1 w ⟨by omega, hu0_le⟩ ⟨le_rfl, by dsimp [R]; nlinarith⟩
      ⟨le_rfl, by dsimp [R]; nlinarith⟩ ⟨by omega, hw_le⟩ (by rw [hu0_red, h1]) rfl (by
        dsimp [w]; linarith)
    rw [h1] at h; simpa using h
  have hw_red : col w = true := by
    have hsK_mem : K + 1 ≤ s + K ∧ s + K ≤ hiB := by
      have h1' : a ≤ s - 1 := by omega
      have h2' : a + s ≤ (a + 1) * (s - 1) := by
        have : s = (s - 1) + 1 := by omega
        nlinarith
      dsimp [hiB]; omega
    have hcsK : col (s + K) = false := hblue_IB (s + K) hsK_mem.1 hsK_mem.2
    have h := avoids_one le_rfl hav (s + K) s s w ⟨by omega, by dsimp [R]; nlinarith⟩
      ⟨by omega, by dsimp [R]; nlinarith⟩ ⟨by omega, by dsimp [R]; nlinarith⟩
      ⟨by omega, hw_le⟩ (by rw [hcsK, hblue_s]) rfl (by dsimp [w]; linarith)
    rw [hblue_s] at h; simpa using h
  rw [hw_blue] at hw_red
  exact Bool.false_ne_true hw_red

/-- Helper for `m = 3`: `K`-shift, `2K`-shift for Blue, and periodicity mod `a` on `[1, K+1]`. -/
private lemma m_eq_3_laws {a K : ℕ} {c : ℤ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hK : (K : ℤ) = (a : ℤ) - c) (hKa : a ≤ K)
    (hav : avoids 3 a c ((a + 3) * K + 1) col) (h1 : col 1 = true) :
    (∀ x, 1 ≤ x → x ≤ K + 1 → col (x + K) = !col x) ∧
    (∀ x, 1 ≤ x → x ≤ K + 1 → col x = false → col (x + 2 * K) = false) ∧
    (∀ u v, 1 ≤ u → u ≤ K + 1 → 1 ≤ v → v ≤ K + 1 → u % a = v % a → col u = col v) := by
  set R := (a + 3) * K + 1
  have hB0 : col (K + 1) = false := by
    have h := avoids_of_mono_all hav 1 1 (K + 1) ⟨le_rfl, by dsimp [R]; nlinarith⟩
      ⟨le_rfl, by dsimp [R]; nlinarith⟩ ⟨by omega, by dsimp [R]; nlinarith⟩ rfl
      (by push_cast; linarith)
    rw [h1] at h; simpa using h
  have step3 : ∀ (x y z : ℕ) {b : Bool}, 1 ≤ x → x ≤ R → 1 ≤ y → y ≤ R → 1 ≤ z → z ≤ R →
      col x = b → col y = b → (x : ℤ) + (a : ℤ) * y - c = z → col z = !b := by
    intro x y z b hx1 hx2 hy1 hy2 hz1 hz2 hcx hcy he
    have h := avoids_one le_rfl hav x y y z ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ⟨hy1, hy2⟩ ⟨hz1, hz2⟩
      (by rw [hcx, hcy]) rfl (by push_cast; linarith)
    rw [hcy] at h; exact h
  have law0 : ∀ x, 1 ≤ x → x ≤ K + 1 → col (x + K) = !col x := by
    intro x hx1 hx2
    cases hcx : col x
    · have hu : col (x + (a + 1) * K) = true := by
        have := step3 x (K + 1) (x + (a + 1) * K) hx1 (by dsimp [R]; nlinarith)
          (by omega) (by dsimp [R]; nlinarith) (by omega) (by dsimp [R]; nlinarith)
          hcx hB0 (by push_cast; nlinarith)
        simpa using this
      have hv : col (x + (a + 2) * K) = false := by
        have := step3 (x + (a + 1) * K) 1 (x + (a + 2) * K) (by omega) (by dsimp [R]; nlinarith)
          le_rfl (by dsimp [R]; nlinarith) (by omega) (by dsimp [R]; nlinarith)
          hu h1 (by push_cast; nlinarith)
        simpa using this
      cases hxK : col (x + K)
      · have hv2 : col (x + (a + 2) * K) = true := by
          have := step3 (x + K) (K + 1) (x + (a + 2) * K) (by omega) (by dsimp [R]; nlinarith)
            (by omega) (by dsimp [R]; nlinarith) (by omega) (by dsimp [R]; nlinarith)
            hxK hB0 (by push_cast; nlinarith)
          simpa using this
        rw [hv] at hv2; exact absurd hv2 Bool.false_ne_true
      · rfl
    · have := step3 x 1 (x + K) hx1 (by dsimp [R]; nlinarith) le_rfl (by dsimp [R]; nlinarith)
        (by omega) (by dsimp [R]; nlinarith) hcx h1 (by push_cast; linarith)
      simpa using this
  have blue_2K : ∀ x, 1 ≤ x → x ≤ K + 1 → col x = false → col (x + 2 * K) = false := by
    intro x hx1 hx2 hcx
    have hxK : col (x + K) = true := by rw [law0 x hx1 hx2, hcx]; rfl
    have := step3 (x + K) 1 (x + 2 * K) (by omega) (by dsimp [R]; nlinarith)
      le_rfl (by dsimp [R]; nlinarith) (by omega) (by dsimp [R]; nlinarith)
      hxK h1 (by push_cast; linarith)
    simpa using this
  have period_step : ∀ x, 1 ≤ x → x + a ≤ K + 1 → col (x + a) = col x := by
    intro x hx1 hxa
    have hle_K1 : K + 1 ≤ R := by dsimp [R]; nlinarith only [ha, hKa]
    have hle_2K : 2 + K ≤ R := by dsimp [R]; nlinarith only [ha, hKa]
    have hle_x1 : x ≤ R := by omega
    have hle_xK : x + a + K ≤ R := by dsimp [R]; nlinarith only [ha, hKa, hxa]
    have hle_u : x + a + (a + 1) * K ≤ R := by dsimp [R]; nlinarith only [ha, hKa, hxa]
    have hle_v : x + a + (a + 2) * K ≤ R := by dsimp [R]; nlinarith only [ha, hKa, hxa]
    cases hcx : col x <;> cases hc2 : col 2
    · have h1' : col (x + a + K) = true := by
        have := step3 x 2 (x + a + K) hx1 hle_x1 (by omega) (by omega) (by omega) hle_xK
          hcx hc2 (by push_cast; linarith)
        simpa using this
      have h0 := law0 (x + a) (by omega) hxa
      rw [h1'] at h0; cases h : col (x + a)
      · rfl
      · rw [h] at h0; simp at h0
    · have h2K_b : col (2 + K) = false := by rw [law0 2 (by omega) (by omega), hc2]; rfl
      have hu : col (x + a + (a + 1) * K) = true := by
        have := step3 x (2 + K) (x + a + (a + 1) * K) hx1 hle_x1 (by omega) hle_2K
          (by omega) hle_u hcx h2K_b (by push_cast; nlinarith only [hK])
        simpa using this
      have hv : col (x + a + (a + 2) * K) = false := by
        have := step3 (x + a + (a + 1) * K) 1 (x + a + (a + 2) * K) (by omega) hle_u
          le_rfl (by omega) (by omega) hle_v hu h1 (by push_cast; nlinarith only [hK])
        simpa using this
      cases hxa_c : col (x + a)
      · rfl
      · have hxaK : col (x + a + K) = false := by rw [law0 (x + a) (by omega) hxa, hxa_c]; rfl
        have hv2 : col (x + a + (a + 2) * K) = true := by
          have := step3 (x + a + K) (K + 1) (x + a + (a + 2) * K) (by omega) hle_xK
            (by omega) hle_K1 (by omega) hle_v hxaK hB0 (by push_cast; nlinarith only [hK])
          simpa using this
        rw [hv] at hv2; exact absurd hv2 Bool.false_ne_true
    · have h2K_r : col (2 + K) = true := by rw [law0 2 (by omega) (by omega), hc2]; rfl
      have hu : col (x + a + (a + 1) * K) = false := by
        have := step3 x (2 + K) (x + a + (a + 1) * K) hx1 hle_x1 (by omega) hle_2K
          (by omega) hle_u hcx h2K_r (by push_cast; nlinarith only [hK])
        simpa using this
      cases hxa_c : col (x + a)
      · have hu2 : col (x + a + (a + 1) * K) = true := by
          have := step3 (x + a) (K + 1) (x + a + (a + 1) * K) (by omega) (by omega)
            (by omega) hle_K1 (by omega) hle_u hxa_c hB0 (by push_cast; nlinarith only [hK])
          simpa using this
        rw [hu] at hu2; exact absurd hu2 Bool.false_ne_true
      · rfl
    · have h1' : col (x + a + K) = false := by
        have := step3 x 2 (x + a + K) hx1 hle_x1 (by omega) (by omega) (by omega) hle_xK
          hcx hc2 (by push_cast; linarith)
        simpa using this
      have h0 := law0 (x + a) (by omega) hxa
      rw [h1'] at h0; cases h : col (x + a)
      · rw [h] at h0; simp at h0
      · rfl
  have period_mul : ∀ k x, 1 ≤ x → x + a * k ≤ K + 1 → col (x + a * k) = col x := by
    intro k
    induction k with
    | zero => intro x _ _; simp
    | succ k ih =>
      intro x hx1 hle
      have h1' : x + a * (k + 1) = (x + a * k) + a := by ring
      rw [h1', period_step (x + a * k) (by omega) (by omega), ih x hx1 (by omega)]
  have period_mod : ∀ u v, 1 ≤ u → u ≤ K + 1 → 1 ≤ v → v ≤ K + 1 → u % a = v % a →
      col u = col v := by
    intro u v hu1 hu2 hv1 hv2 hmod
    have haux : ∀ p q, 1 ≤ p → p ≤ q → q ≤ K + 1 → p % a = q % a → col p = col q := by
      intro p q hp1 hpq hq2 hpm
      have hdiv : a ∣ (q - p) := by
        refine ⟨q / a - p / a, ?_⟩
        have h1' := Nat.div_add_mod p a
        have h2' := Nat.div_add_mod q a
        have h3' : p / a ≤ q / a := Nat.div_le_div_right hpq
        rw [Nat.mul_sub]; omega
      obtain ⟨k, hk⟩ := hdiv
      have hqeq : q = p + a * k := by omega
      rw [hqeq, period_mul k p hp1 (by omega)]
    rcases le_total u v with huv | hvu
    · exact haux u v hu1 huv hv2 hmod
    · exact (haux v u hv1 hvu hu2 hmod.symm).symm
  exact ⟨law0, blue_2K, period_mod⟩

/-- For `m = 3`, `a ≥ 3` odd, `c ≤ -a(a-3)/2`, if `[1, s - 1]` is Red and `s ∈ [2, a]` is Blue,
contradiction via the `K`-shift law and periodicity modulo `a` on `[1, K + 1]`. -/
private lemma m_eq_3_s_le_a {a : ℕ} {c : ℤ} {K s : ℕ} {col : ℕ → Bool}
    (ha : 3 ≤ a) (hodd : a % 2 = 1) (hc : c ≤ -((a : ℤ) * (a - 3) / 2))
    (hK : (K : ℤ) = (a : ℤ) - c) (hs2 : 2 ≤ s) (hsa : s ≤ a)
    (hav : avoids 3 a c ((a + 3) * K + 1) col)
    (hred : ∀ t, 1 ≤ t → t ≤ s - 1 → col t = true) (hblue_s : col s = false) : False := by
  set R := (a + 3) * K + 1
  have h1 : col 1 = true := hred 1 le_rfl (by omega)
  have h2K : a * (a - 1) ≤ 2 * K := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (a : ℤ) - 3 = 2 * q := ⟨((a : ℤ) - 3) / 2, by omega⟩
    have hdiv : (a : ℤ) * (a - 3) / 2 * 2 = (a : ℤ) * (a - 3) := by
      have : (a : ℤ) * (a - 3) = 2 * ((a : ℤ) * q) := by rw [hq]; ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]; ring
    have h1' : ((a * (a - 1) : ℕ) : ℤ) ≤ 2 * (K : ℤ) := by
      have : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
      push_cast; nlinarith
    exact_mod_cast h1'
  have hKa : a ≤ K := by
    have h1' : 2 ≤ a - 1 := by omega
    have h2' : 2 * a ≤ a * (a - 1) := by nlinarith only [ha, h1']
    omega
  obtain ⟨law0, blue_2K, period_mod⟩ := m_eq_3_laws ha hK hKa hav h1
  have step3 : ∀ (x y z : ℕ) {b : Bool}, 1 ≤ x → x ≤ R → 1 ≤ y → y ≤ R → 1 ≤ z → z ≤ R →
      col x = b → col y = b → (x : ℤ) + (a : ℤ) * y - c = z → col z = !b := by
    intro x y z b hx1 hx2 hy1 hy2 hz1 hz2 hcx hcy he
    have h := avoids_one le_rfl hav x y y z ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ⟨hy1, hy2⟩ ⟨hz1, hz2⟩
      (by rw [hcx, hcy]) rfl (by push_cast; linarith)
    rw [hcy] at h; exact h
  let S := (Finset.Icc 1 a).filter (fun r => col r = true)
  let T := (Finset.Icc 1 a).filter (fun r => col r = false)
  have hST_card : S.card + T.card = a := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 a)
      (p := fun r => col r = true)
    have hT : (Finset.Icc 1 a).filter (fun r => ¬ col r = true) = T := by
      ext r; simp [T]
    rw [hT, Nat.card_Icc] at h
    change S.card + T.card = a + 1 - 1 at h
    omega
  let f : ℕ → ℕ := fun r => (r + a * K - K - 1) % a + 1
  have hf_mem : ∀ r, 1 ≤ f r ∧ f r ≤ a := fun r => by
    dsimp [f]; have := Nat.mod_lt (r + a * K - K - 1) (by omega : 0 < a); omega
  have hf_inj : Set.InjOn f (Finset.Icc 1 a) := by
    intro r1 hr1 r2 hr2 hfeq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hr1 hr2
    have hmod : (r1 + a * K - K - 1) % a = (r2 + a * K - K - 1) % a := by
      dsimp [f] at hfeq; omega
    have h1' : K + 1 ≤ r1 + a * K := by nlinarith
    have h2' : K + 1 ≤ r2 + a * K := by nlinarith
    have hmod_r : r1 % a = r2 % a := by
      have hmul : (r1 + a * K - K - 1 + (K + 1)) % a = (r2 + a * K - K - 1 + (K + 1)) % a := by
        rw [Nat.add_mod, hmod, ← Nat.add_mod]
      have he1 : r1 + a * K - K - 1 + (K + 1) = r1 + a * K := by omega
      have he2 : r2 + a * K - K - 1 + (K + 1) = r2 + a * K := by omega
      rw [he1, he2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmul
      exact hmul
    by_cases h1a : r1 = a <;> by_cases h2a : r2 = a
    · omega
    · rw [h1a, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_r; omega
    · rw [h2a, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_r; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_r; exact hmod_r
  have hT_le : T.card ≤ (a - 1) / 2 := by
    by_cases hs_half : s ≤ (a + 1) / 2
    · have hTS : T.card ≤ S.card := by
        apply Finset.card_le_card_of_injOn f
        · intro r hr
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_Icc] at hr
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨hf_mem r, ?_⟩
          let q := (K + 1 - r) / a
          let x := r + a * q
          have hx_lo : K + 2 - a ≤ x := by
            dsimp [x, q]; have := Nat.div_add_mod (K + 1 - r) a
            have := Nat.mod_lt (K + 1 - r) (by omega : 0 < a); omega
          have hx_hi : x ≤ K + 1 := by
            dsimp [x, q]; have := Nat.mul_div_le (K + 1 - r) a; omega
          have hcx : col x = false := by
            rw [period_mod x r (by omega) hx_hi hr.1.1 (by omega) (by dsimp [x]; simp), hr.2]
          let w := x + a * (s - 1) - K
          have hw_lo : 2 ≤ w := by
            have : a ≤ a * (s - 1) := Nat.le_mul_of_pos_right a (by omega)
            dsimp [w]; omega
          have hw_hi : w ≤ K + 1 := by
            have hsm : a * (s - 1) ≤ K := by
              have h1' : 2 * (s - 1) ≤ a - 1 := by omega
              have h2' : 2 * (a * (s - 1)) ≤ a * (a - 1) := by
                calc 2 * (a * (s - 1)) = a * (2 * (s - 1)) := by ring
                  _ ≤ a * (a - 1) := Nat.mul_le_mul_left a h1'
              omega
            dsimp [w]; omega
          have hcw : col w = true := by
            have hxR : x ≤ R := by dsimp [R]; nlinarith only [hx_hi, ha, hKa]
            have hsR : s ≤ R := by dsimp [R]; nlinarith only [hsa, ha, hKa]
            have hzR : w + 2 * K ≤ R := by dsimp [R]; nlinarith only [hw_hi, ha, hKa]
            have hz_red : col (w + 2 * K) = true := by
              have := step3 x s (w + 2 * K) (by omega) hxR (by omega) hsR (by omega) hzR
                hcx hblue_s (by
                  have h1' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
                  have h2' : K ≤ x + a * (s - 1) := by omega
                  dsimp [w]; rw [Nat.cast_sub h2']; push_cast; nlinarith only [hK, h1'])
              simpa using this
            cases hcw' : col w
            · have hz_blue := blue_2K w (by omega) hw_hi hcw'
              rw [hz_red] at hz_blue; exact absurd hz_blue Bool.false_ne_true.symm
            · rfl
          have hw_mod : w % a = (f r) % a := by
            have h1' : K ≤ x + a * (s - 1) := by omega
            have h2' : K + 1 ≤ r + a * K := by nlinarith only [hr.1.1, ha, hKa]
            have h3 : (w + K) % a = r % a := by
              have : w + K = r + a * (q + (s - 1)) := by dsimp [w, x]; rw [Nat.mul_add]; omega
              rw [this, Nat.add_mul_mod_self_left]
            have h4 : (f r + K) % a = r % a := by
              have hf1 : (f r - 1) % a = (r + a * K - K - 1) % a := by
                dsimp [f]; simp
              have h5 : (f r + K) % a = ((f r - 1) + (K + 1)) % a := by
                have := (hf_mem r).1; congr 1; omega
              rw [h5, Nat.add_mod, hf1, ← Nat.add_mod]
              have h6 : r + a * K - K - 1 + (K + 1) = r + a * K := by omega
              rw [h6, Nat.add_mul_mod_self_left]
            have h7 : (w + K) % a = (f r + K) % a := h3.trans h4.symm
            have h8 : (w + K + (a - K % a)) % a = (f r + K + (a - K % a)) % a := by
              rw [Nat.add_mod, h7, ← Nat.add_mod]
            have hKmod : (K + (a - K % a)) % a = 0 := by
              have hlt := Nat.mod_lt K (by omega : 0 < a)
              have hdiv := Nat.div_add_mod K a
              have : K + (a - K % a) = a * (K / a + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [this, Nat.mul_mod_right]
            have h9 : ∀ u, (u + K + (a - K % a)) % a = u % a := fun u => by
              rw [Nat.add_assoc, Nat.add_mod, hKmod, Nat.add_zero, Nat.mod_mod]
            rw [h9 w, h9 (f r)] at h8
            exact h8
          rw [← period_mod w (f r) (by omega) hw_hi (hf_mem r).1 ((hf_mem r).2.trans (by omega))
            hw_mod, hcw]
        · exact hf_inj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1)
      omega
    · have hsub : Finset.Icc 1 ((a + 1) / 2) ⊆ S := by
        intro r hr
        simp only [Finset.mem_Icc] at hr
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hr.1, by omega⟩, hred r hr.1 (by omega)⟩
      have hS_ge : (a + 1) / 2 ≤ S.card := by
        have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
      omega
  have hex_y : ∃ y, s + 1 ≤ y ∧ y ≤ s + (a - 1) / 2 ∧ col y = true := by
    by_contra hall
    push Not at hall
    let g : ℕ → ℕ := fun y => (y - 1) % a + 1
    have hcard : (Finset.Icc s (s + (a - 1) / 2)).card ≤ T.card := by
      apply Finset.card_le_card_of_injOn g
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_Icc] at hy
        simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_Icc]
        have hg_mem : 1 ≤ g y ∧ g y ≤ a := by
          dsimp [g]; have := Nat.mod_lt (y - 1) (by omega : 0 < a); omega
        refine ⟨hg_mem, ?_⟩
        have hy_le : y ≤ K + 1 := by
          have h1' : 2 * (a + (a - 1) / 2) ≤ 3 * a - 1 := by omega
          have h2' : 3 * a - 1 ≤ a * (a - 1) + 2 := by
            have hcast : ((3 * a - 1 : ℕ) : ℤ) ≤ ((a * (a - 1) + 2 : ℕ) : ℤ) := by
              have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
              have ha3 : ((3 * a - 1 : ℕ) : ℤ) = 3 * (a : ℤ) - 1 := by omega
              have haZ : (3 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
              push_cast; nlinarith only [haZ, ha1, ha3]
            exact_mod_cast hcast
          omega
        have hcy : col y = false := by
          by_cases hys : y = s
          · rw [hys]; exact hblue_s
          · have hne := hall y (by omega) hy.2
            cases h : col y <;> simp_all
        have hmod : y % a = (g y) % a := by
          dsimp [g]
          have h1' : y = (y - 1) + 1 := by omega
          conv_lhs => rw [h1', Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        rw [← period_mod y (g y) (by omega) hy_le hg_mem.1 (by omega) hmod, hcy]
      · intro y1 hy1 y2 hy2 hgeq
        simp only [Finset.coe_Icc, Set.mem_Icc] at hy1 hy2
        have hmod : (y1 - 1) % a = (y2 - 1) % a := by dsimp [g] at hgeq; omega
        rcases le_total y1 y2 with h12 | h21
        · have hlt : y2 - y1 < a := by omega
          have hd : (y2 - y1) % a = 0 := by
            have : y2 - 1 = (y1 - 1) + (y2 - y1) := by omega
            have h1' := Nat.div_add_mod (y1 - 1) a
            have h2' := Nat.div_add_mod (y2 - 1) a
            have h3' : a * ((y2 - 1) / a - (y1 - 1) / a) = y2 - y1 := by
              have hdiv_le : (y1 - 1) / a ≤ (y2 - 1) / a := Nat.div_le_div_right (by omega)
              rw [Nat.mul_sub]; omega
            rw [← h3', Nat.mul_mod_right]
          rw [Nat.mod_eq_of_lt hlt] at hd; omega
        · have hlt : y1 - y2 < a := by omega
          have hd : (y1 - y2) % a = 0 := by
            have h1' := Nat.div_add_mod (y1 - 1) a
            have h2' := Nat.div_add_mod (y2 - 1) a
            have h3' : a * ((y1 - 1) / a - (y2 - 1) / a) = y1 - y2 := by
              have hdiv_le : (y2 - 1) / a ≤ (y1 - 1) / a := Nat.div_le_div_right (by omega)
              rw [Nat.mul_sub]; omega
            rw [← h3', Nat.mul_mod_right]
          rw [Nat.mod_eq_of_lt hlt] at hd; omega
    rw [Nat.card_Icc] at hcard
    omega
  obtain ⟨y, hy_lo, hy_hi, hcy⟩ := hex_y
  have hy_le_K1 : y ≤ K + 1 := by
    have h1' : 2 * (a + (a - 1) / 2) ≤ 3 * a - 1 := by omega
    have h2' : 3 * a - 1 ≤ a * (a - 1) + 2 := by
      have hcast : ((3 * a - 1 : ℕ) : ℤ) ≤ ((a * (a - 1) + 2 : ℕ) : ℤ) := by
        have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
        have ha3 : ((3 * a - 1 : ℕ) : ℤ) = 3 * (a : ℤ) - 1 := by omega
        have haZ : (3 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
        push_cast; nlinarith only [haZ, ha1, ha3]
      exact_mod_cast hcast
    omega
  have hST_le : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro r hr
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hr
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨hf_mem r, ?_⟩
      let q := (K + 1 - r) / a
      let x := r + a * q
      have hx_lo : K + 2 - a ≤ x := by
        dsimp [x, q]; have := Nat.div_add_mod (K + 1 - r) a
        have := Nat.mod_lt (K + 1 - r) (by omega : 0 < a); omega
      have hx_hi : x ≤ K + 1 := by
        dsimp [x, q]; have := Nat.mul_div_le (K + 1 - r) a; omega
      have hcx : col x = true := by
        rw [period_mod x r (by omega) hx_hi hr.1.1 (by omega) (by dsimp [x]; simp), hr.2]
      let w := x + a * (y - s) - K
      have hw_lo : 2 ≤ w := by
        have : a ≤ a * (y - s) := Nat.le_mul_of_pos_right a (by omega)
        dsimp [w]; omega
      have hw_hi : w ≤ K + 1 := by
        have hys : a * (y - s) ≤ K := by
          have h1' : 2 * (y - s) ≤ a - 1 := by omega
          have h2' : 2 * (a * (y - s)) ≤ a * (a - 1) := by
            calc 2 * (a * (y - s)) = a * (2 * (y - s)) := by ring
              _ ≤ a * (a - 1) := Nat.mul_le_mul_left a h1'
          omega
        dsimp [w]; omega
      have hcw : col w = false := by
        let z := w + a * (s - 1) + 2 * K
        have hz_le : z ≤ R := by
          have h1' : a * (s - 1) ≤ a * (a - 1) := Nat.mul_le_mul_left a (by omega)
          dsimp [z, R]; nlinarith only [hw_hi, h1', h2K, ha, hKa]
        have hxR : x ≤ R := by dsimp [R]; nlinarith only [hx_hi, ha, hKa]
        have hyR : y ≤ R := by dsimp [R]; nlinarith only [hy_le_K1, ha, hKa]
        have hsR : s ≤ R := by dsimp [R]; nlinarith only [hsa, ha, hKa]
        have hwKR : w + K ≤ R := by dsimp [R]; nlinarith only [hw_hi, ha, hKa]
        have hz_blue : col z = false := by
          have := step3 x y z (by omega) hxR (by omega) hyR (by omega) hz_le hcx hcy (by
              have h1' : ((y - s : ℕ) : ℤ) = (y : ℤ) - s := by omega
              have h2' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
              have h3' : K ≤ x + a * (y - s) := by omega
              dsimp [z, w]; rw [Nat.cast_sub h3']; push_cast; nlinarith only [hK, h1', h2'])
          simpa using this
        cases hcw' : col w
        · rfl
        · have hwK : col (w + K) = false := by rw [law0 w (by omega) hw_hi, hcw']; rfl
          have hz_red : col z = true := by
            have := step3 (w + K) s z (by omega) hwKR (by omega) hsR (by omega) hz_le
              hwK hblue_s (by
                have h2' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
                dsimp [z]; nlinarith only [hK, h2'])
            simpa using this
          rw [hz_blue] at hz_red; exact absurd hz_red Bool.false_ne_true
      have hw_mod : w % a = (f r) % a := by
        have h1' : K ≤ x + a * (y - s) := by omega
        have h2' : K + 1 ≤ r + a * K := by nlinarith only [hr.1.1, ha, hKa]
        have h3 : (w + K) % a = r % a := by
          have : w + K = r + a * (q + (y - s)) := by dsimp [w, x]; rw [Nat.mul_add]; omega
          rw [this, Nat.add_mul_mod_self_left]
        have h4 : (f r + K) % a = r % a := by
          have hf1 : (f r - 1) % a = (r + a * K - K - 1) % a := by
            dsimp [f]; simp
          have h5 : (f r + K) % a = ((f r - 1) + (K + 1)) % a := by
            have := (hf_mem r).1; congr 1; omega
          rw [h5, Nat.add_mod, hf1, ← Nat.add_mod]
          have h6 : r + a * K - K - 1 + (K + 1) = r + a * K := by omega
          rw [h6, Nat.add_mul_mod_self_left]
        have h7 : (w + K) % a = (f r + K) % a := h3.trans h4.symm
        have h8 : (w + K + (a - K % a)) % a = (f r + K + (a - K % a)) % a := by
          rw [Nat.add_mod, h7, ← Nat.add_mod]
        have hKmod : (K + (a - K % a)) % a = 0 := by
          have hlt := Nat.mod_lt K (by omega : 0 < a)
          have hdiv := Nat.div_add_mod K a
          have : K + (a - K % a) = a * (K / a + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.mul_mod_right]
        have h9 : ∀ u, (u + K + (a - K % a)) % a = u % a := fun u => by
          rw [Nat.add_assoc, Nat.add_mod, hKmod, Nat.add_zero, Nat.mod_mod]
        rw [h9 w, h9 (f r)] at h8
        exact h8
      rw [← period_mod w (f r) (by omega) hw_hi (hf_mem r).1 ((hf_mem r).2.trans (by omega))
        hw_mod, hcw]
    · exact hf_inj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1)
  omega

/-! ### Main theorems -/

/-- **Theorem 3** (quoted): let `a ≥ 3`, `m ≥ 3` have the same parity and
`a' = a + m - 3`. If (i) `m = 3` and `c ≤ -a(a-3)/2`, or (ii) `m ≥ 4` and
`c < -(a' + 3)(a - 2)`, then the Rado number of
`∑_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c` is `(a' + 3)(a' - c) + 1`.

Source: Srashti Dwivedi and Amitabha Tripathi, "On the Two-Color Disjunctive
Rado Number for the Equations `∑_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c_j`,
`j = 1, 2`", INTEGERS 25 (2025), Article A108, Theorem 3 (from [4, Theorem 3]
and [5, Theorem 5]). -/
theorem isLeast_disjRadoSet_single (a m : ℕ) (c : ℤ) (ha : 3 ≤ a) (hm : 3 ≤ m)
    (hpar : a % 2 = m % 2)
    (hc : (m = 3 ∧ c ≤ -((a : ℤ) * (a - 3) / 2)) ∨
      (4 ≤ m ∧ c < -(((a : ℤ) + m - 3 + 3) * (a - 2)))) :
    IsLeast (disjRadoSet m a {c}) ((((a : ℤ) + m - 3 + 3) * ((a : ℤ) + m - 3 - c) + 1).toNat) := by
  let K : ℕ := ((a : ℤ) + m - 3 - c).toNat
  have hK : (K : ℤ) = (a : ℤ) + m - 3 - c := by
    apply Int.toNat_of_nonneg
    rcases hc with ⟨rfl, hc3⟩ | ⟨hm4, hc4⟩
    · have : (0 : ℤ) ≤ (a : ℤ) * (a - 3) / 2 := Int.ediv_nonneg (by nlinarith) (by norm_num)
      linarith
    · nlinarith
  have hKa : a ≤ K := by
    have : (a : ℤ) ≤ (K : ℤ) := by
      rcases hc with ⟨rfl, hc3⟩ | ⟨hm4, hc4⟩
      · have : (0 : ℤ) ≤ (a : ℤ) * (a - 3) / 2 := Int.ediv_nonneg (by nlinarith) (by norm_num)
        push_cast at hK; linarith
      · nlinarith
    exact_mod_cast this
  have hR_eq : (((a : ℤ) + m - 3 + 3) * ((a : ℤ) + m - 3 - c) + 1).toNat =
      (a + m - 3 + 3) * K + 1 := by
    have hcast : ((((a : ℤ) + m - 3 + 3) * ((a : ℤ) + m - 3 - c) + 1).toNat : ℤ) =
        (((a + m - 3 + 3) * K + 1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by nlinarith)]
      have : ((a + m - 3 : ℕ) : ℤ) = (a : ℤ) + m - 3 := by omega
      push_cast; nlinarith
    exact_mod_cast hcast
  rw [hR_eq]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · by_contra hnot
    rw [not_radoGood_iff_exists_avoids] at hnot
    obtain ⟨col, h1, hav_all⟩ := hnot
    have hav := hav_all c (Finset.mem_singleton_self c)
    by_cases hmono : ∀ t, 1 ≤ t → t ≤ K → col t = true
    · exact mono_contradiction_single ha hm hK hKa hav hmono
    · push Not at hmono
      have hex : ∃ s, 1 ≤ s ∧ s ≤ K ∧ col s = false := by
        obtain ⟨t, ht1, ht2, hct⟩ := hmono
        exact ⟨t, ht1, ht2, by cases h : col t <;> simp_all⟩
      classical
      let s := Nat.find hex
      have hs_spec : 1 ≤ s ∧ s ≤ K ∧ col s = false := Nat.find_spec hex
      have hs2 : 2 ≤ s := by
        by_contra hlt; have : s = 1 := by omega
        rw [this] at hs_spec; rw [h1] at hs_spec; exact Bool.false_ne_true hs_spec.2.2.symm
      have hred : ∀ t, 1 ≤ t → t ≤ s - 1 → col t = true := by
        intro t ht1 ht2
        by_contra hne
        have hfalse : col t = false := by cases h : col t <;> simp_all
        exact Nat.find_min hex (by omega) ⟨ht1, by omega, hfalse⟩
      rcases hc with ⟨rfl, hc3⟩ | ⟨hm4, hc4⟩
      · have hodd : a % 2 = 1 := by omega
        have hK3 : (K : ℤ) = (a : ℤ) - c := by push_cast at hK; linarith
        have hav3 : avoids 3 a c ((a + 3) * K + 1) col := by simpa using hav
        by_cases hsa : s ≤ a
        · exact m_eq_3_s_le_a ha hodd hc3 hK3 hs2 hsa hav3 hred hs_spec.2.2
        · exact m_eq_3_s_ge_a_succ ha hK3 (by omega) hs_spec.2.1 hav3 hred hs_spec.2.2
      · by_cases hs3 : 3 ≤ s
        · have hZ_le : 3 * K + (a + m - 3) * (s - 1) + 1 ≤ (a + m - 3 + 3) * K + 1 := by
            have := hs_spec.2.1
            have : (a + m - 3) * (s - 1) ≤ (a + m - 3) * K := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.add_mul]
            omega
          exact m_ge_4_s_ge_3_contradiction ha hm4 hK hs3 hs_spec.2.1 hZ_le hav hred hs_spec.2.2
        · have hs_eq : s = 2 := by omega
          rw [hs_eq] at hs_spec
          have hR_ge : (a + m - 3 + 2) * K + 1 ≤ (a + m - 3 + 3) * K + 1 := by
            have := Nat.mul_le_mul_right K (show a + m - 3 + 2 ≤ a + m - 3 + 3 by omega)
            omega
          exact m_ge_4_s_eq_2_contradiction ha hm4 hpar hc4 hK hR_ge hav h1 hs_spec.2.2
  · intro R' hR'
    by_contra hlt
    have hle : R' ≤ (a + m - 3 + 3) * K := by omega
    have hav := avoids_three_block_gen ha hm hK (by omega) (by omega) le_rfl hle
    have hnot : ¬ radoGood m a {c} R' := by
      rw [not_radoGood_iff_exists_avoids]
      refine ⟨fun n => decide (n ≤ K ∨ (a + m - 3 + 2) * K < n),
        by simp [show 1 ≤ K by omega], fun d hd => ?_⟩
      rw [Finset.mem_singleton.mp hd]
      exact hav
    exact hnot hR'.2

private lemma pair_4b_upper {a m K : ℕ} {c₁ c₂ : ℤ}
    (ha : 3 ≤ a) (hm : 4 ≤ m) (hpar : a % 2 = m % 2)
    (hc₁ : c₁ < -(((a : ℤ) + m - 3 + 3) * (a - 2)))
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c₁)
    (hc2_lo : ((a : ℤ) + m - 3 + 2) * c₁ - ((a : ℤ) + m - 3) * ((a : ℤ) + m - 3 + 1) ≤ c₂)
    (hc2_hi : c₂ < c₁ - ((a : ℤ) + m - 3)) :
    radoGood m a {c₁, c₂} ((a + m - 3 + 2) * K + 1) := by
  set ap := a + m - 3
  set a' : ℤ := (a : ℤ) + m - 3
  have hap_ge : 4 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = a' := by dsimp [ap, a']; omega
  have hKa : a ≤ K := by
    have : (a : ℤ) ≤ (K : ℤ) := by nlinarith
    exact_mod_cast this
  have hK_big : ap * (a - 1) + 1 ≤ K := by
    have h1' : ((ap * (a - 1) + 1 : ℕ) : ℤ) ≤ (K : ℤ) := by
      have : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
      push_cast; nlinarith
    exact_mod_cast h1'
  by_contra hnot
  rw [not_radoGood_iff_exists_avoids] at hnot
  obtain ⟨col, h1, hav_all⟩ := hnot
  have hav1 := hav_all c₁ (by simp)
  have hav2 := hav_all c₂ (by simp)
  by_cases hmono : ∀ t, 1 ≤ t → t ≤ K → col t = true
  · exact mono_contradiction_4b ha hm hK hKa hc2_lo hc2_hi hav1 hav2 hmono
  · push Not at hmono
    have hex : ∃ s, 1 ≤ s ∧ s ≤ K ∧ col s = false := by
      obtain ⟨t, ht1, ht2, hct⟩ := hmono
      exact ⟨t, ht1, ht2, by cases h : col t <;> simp_all⟩
    classical
    let s := Nat.find hex
    have hs_spec : 1 ≤ s ∧ s ≤ K ∧ col s = false := Nat.find_spec hex
    have hs2 : 2 ≤ s := by
      by_contra hlt; have : s = 1 := by omega
      rw [this] at hs_spec; rw [h1] at hs_spec; exact Bool.false_ne_true hs_spec.2.2.symm
    have hred : ∀ t, 1 ≤ t → t ≤ s - 1 → col t = true := by
      intro t ht1 ht2
      by_contra hne
      have hfalse : col t = false := by cases h : col t <;> simp_all
      exact Nat.find_min hex (by omega) ⟨ht1, by omega, hfalse⟩
    by_cases hs3 : 3 ≤ s
    · by_cases hZ_le : 3 * K + ap * (s - 1) + 1 ≤ (ap + 2) * K + 1
      · exact m_ge_4_s_ge_3_contradiction ha hm hK hs3 hs_spec.2.1 hZ_le hav1 hred hs_spec.2.2
      · set R := (ap + 2) * K + 1
        have hs_large : (ap - 1) * K < ap * (s - 1) := by
          have h1' : (ap + 2) * K = 3 * K + (ap - 1) * K := by
            have : ap + 2 = 3 + (ap - 1) := by omega
            rw [this, Nat.add_mul]
          omega
        have hs_ge_a : a ≤ s - 1 := by
          have h3 : 3 ≤ ap - 1 := by omega
          have hlt : ap * (a - 1) < ap * (s - 1) := by nlinarith only [hs_large, hK_big, h3]
          have : a - 1 < s - 1 := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
          omega
        have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = a' + 1 := by dsimp [a']; omega
        have hap0 : ((m - 3 : ℕ) : ℤ) + (a : ℤ) = a' := by dsimp [a']; omega
        have hs_le_R : s ≤ R := by
          have := hs_spec.2.1; dsimp [R]; nlinarith only [this, hap_ge]
        have hs1_le_R : s - 1 ≤ R := by omega
        let u0 := (ap + 1) * s + K - ap
        have hu0_pos : 1 ≤ u0 := by
          have : ap < (ap + 1) * s + K := by nlinarith only [hap_ge, hs3]
          dsimp [u0]; omega
        have hu0_cast : (u0 : ℤ) = (a' + 1) * s - c₁ := by
          have hle : ap ≤ (ap + 1) * s + K := by nlinarith only [hap_ge, hs3]
          dsimp [u0]; rw [Nat.cast_sub hle]; push_cast; nlinarith only [hap_cast, hK]
        have hu0_le : u0 ≤ R := by
          have : (u0 : ℤ) ≤ (R : ℤ) := by
            have hsK : (s : ℤ) ≤ K := by exact_mod_cast hs_spec.2.1
            dsimp [R]; nlinarith only [hu0_cast, hap_cast, hK, hsK, hap_ge]
          exact_mod_cast this
        have hu0_red : col u0 = true := by
          have h := avoids_of_mono_all hav1 s s u0 ⟨by omega, hs_le_R⟩
            ⟨by omega, hs_le_R⟩ ⟨hu0_pos, hu0_le⟩ rfl (by nlinarith only [hu0_cast, hap1])
          rw [hs_spec.2.2] at h; simpa using h
        by_cases hsub : a' + 1 - c₂ ≤ (u0 : ℤ)
        · have hu0_blue : col u0 = false := by
            have hlo : ((m - 2 : ℕ) : ℤ) * (1 : ℕ) + (a : ℤ) * (1 : ℕ) - c₂ ≤ u0 := by
              push_cast; linarith only [hsub, hap1]
            have hhi : (u0 : ℤ) ≤
                ((m - 2 : ℕ) : ℤ) * (s - 1 : ℕ) + (a : ℤ) * (s - 1 : ℕ) - c₂ := by
              have h1s : 1 ≤ s := by omega
              have : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by rw [Nat.cast_sub h1s]; simp
              nlinarith only [hu0_cast, hap1, hc2_hi, this]
            have := avoids_interval ha (by omega) hav2 le_rfl hs1_le_R
              (by omega) hred ⟨hu0_pos, hu0_le⟩ hlo hhi
            simpa using this
          rw [hu0_red] at hu0_blue; exact Bool.false_ne_true hu0_blue.symm
        · let hiB := (ap + 1) * (s - 1) + K - ap
          have hhiB_cast : (hiB : ℤ) = (a' + 1) * (s - 1 : ℕ) - c₁ := by
            have h1s : 1 ≤ s - 1 := by omega
            have hle : ap ≤ (ap + 1) * (s - 1) + K := by nlinarith only [hap_ge, h1s]
            dsimp [hiB]; rw [Nat.cast_sub hle]; push_cast; nlinarith only [hap_cast, hK]
          have hhiB_le : hiB ≤ R := by
            have : (hiB : ℤ) ≤ (R : ℤ) := by
              have hsK : ((s - 1 : ℕ) : ℤ) ≤ K := by
                have := hs_spec.2.1; exact_mod_cast (show s - 1 ≤ K by omega)
              dsimp [R]; nlinarith only [hhiB_cast, hap_cast, hK, hsK, hap_ge]
            exact_mod_cast this
          have hblue_IB : ∀ t, K + 1 ≤ t → t ≤ hiB → col t = false := by
            intro t ht1 ht2
            have hlo : ((m - 2 : ℕ) : ℤ) * (1 : ℕ) + (a : ℤ) * (1 : ℕ) - c₁ ≤ t := by
              push_cast; nlinarith only [ht1, hap1, hK]
            have hhi : (t : ℤ) ≤
                ((m - 2 : ℕ) : ℤ) * (s - 1 : ℕ) + (a : ℤ) * (s - 1 : ℕ) - c₁ := by
              have ht2' : (t : ℤ) ≤ (hiB : ℤ) := by exact_mod_cast ht2
              nlinarith only [ht2', hhiB_cast, hap1]
            have := avoids_interval ha (by omega) hav1 le_rfl hs1_le_R
              (by omega) hred ⟨by omega, ht2.trans hhiB_le⟩ hlo hhi
            simpa using this
          let L1 := 2 * K + ap * (s - 1) + 1
          let L2 := (a' + 1 - c₂).toNat
          have hL2_cast : (L2 : ℤ) = a' + 1 - c₂ :=
            Int.toNat_of_nonneg (by nlinarith only [hap_ge, hap_cast, hK, hc2_hi, hKa, ha])
          let w := max L1 L2
          have hw_le : w ≤ R := by
            apply max_le
            · have hsK : s - 1 ≤ K := by omega
              have : ap * (s - 1) ≤ ap * K := Nat.mul_le_mul_left ap hsK
              dsimp [L1, R]; rw [Nat.add_mul]; omega
            · have : (L2 : ℤ) ≤ (R : ℤ) := by
                dsimp [R]; nlinarith only [hL2_cast, hap_cast, hK, hc2_lo]
              exact_mod_cast this
          have h4' : (a' - 1) * (K : ℤ) < a' * ((s - 1 : ℕ) : ℤ) := by
            have hsub1 : ((ap - 1 : ℕ) : ℤ) = a' - 1 := by omega
            have hcast : (((ap - 1) * K : ℕ) : ℤ) < ((ap * (s - 1) : ℕ) : ℤ) := by
              exact_mod_cast hs_large
            push_cast at hcast; rw [hsub1, hap_cast] at hcast; linarith
          have ha'4 : (4 : ℤ) ≤ a' := by rw [← hap_cast]; exact_mod_cast hap_ge
          have hw_red : col w = true := by
            have hlo : ((K + 1 : ℕ) : ℤ) + ((m - 3 : ℕ) : ℤ) * s + (a : ℤ) * s - c₁ ≤ w := by
              have h1' : (L1 : ℤ) ≤ (w : ℤ) := by exact_mod_cast le_max_left L1 L2
              have h2' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
              dsimp [L1] at h1'; push_cast at h1' ⊢
              nlinarith only [h1', h2', hap0, hap_cast, hK]
            have hhi : (w : ℤ) ≤ (hiB : ℤ) + ((m - 3 : ℕ) : ℤ) * s + (a : ℤ) * s - c₁ := by
              have h1' : (w : ℤ) ≤ (R : ℤ) := by exact_mod_cast hw_le
              have h3' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
              have hK_ge4 : (4 : ℤ) ≤ K := by omega
              dsimp [R] at h1'
              nlinarith only [h1', h3', h4', hhiB_cast, hap0, hap_cast, hK, ha'4, hK_ge4]
            have := avoids_one_interval (by omega) hav1 (by omega) hhiB_le
              ⟨by omega, hs_le_R⟩ hblue_IB hs_spec.2.2 ⟨by omega, hw_le⟩ hlo hhi
            simpa using this
          have hw_blue : col w = false := by
            have hlo : ((m - 2 : ℕ) : ℤ) * (1 : ℕ) + (a : ℤ) * (1 : ℕ) - c₂ ≤ w := by
              have : (L2 : ℤ) ≤ (w : ℤ) := by exact_mod_cast le_max_right L1 L2
              push_cast; linarith only [this, hL2_cast, hap1]
            have hhi : (w : ℤ) ≤
                ((m - 2 : ℕ) : ℤ) * (s - 1 : ℕ) + (a : ℤ) * (s - 1 : ℕ) - c₂ := by
              have h3' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
              have hK_ge_a' : a' ≤ (K : ℤ) := by nlinarith only [hap_ge, hap_cast, hK, hc₁, ha]
              have hL1_le : (L1 : ℤ) ≤ (a' + 1) * ((s - 1 : ℕ) : ℤ) - c₂ := by
                dsimp [L1]
                nlinarith only [hsub, hu0_cast, h3', h4', hap_cast, hK, ha'4, hK_ge_a']
              have hL2_le : (L2 : ℤ) ≤ (a' + 1) * ((s - 1 : ℕ) : ℤ) - c₂ := by
                have hs1_ge1 : (1 : ℤ) ≤ ((s - 1 : ℕ) : ℤ) := by omega
                nlinarith only [hL2_cast, ha'4, hs1_ge1]
              have hw_le' : (w : ℤ) ≤ (a' + 1) * ((s - 1 : ℕ) : ℤ) - c₂ := by
                dsimp [w]; push_cast; exact max_le hL1_le hL2_le
              nlinarith only [hw_le', hap1]
            have := avoids_interval ha (by omega) hav2 le_rfl hs1_le_R
              (by omega) hred ⟨by omega, hw_le⟩ hlo hhi
            simpa using this
          rw [hw_red] at hw_blue; exact Bool.false_ne_true hw_blue.symm
    · have hs_eq : s = 2 := by omega
      rw [hs_eq] at hs_spec
      exact m_ge_4_s_eq_2_contradiction ha hm hpar hc₁ hK le_rfl hav1 h1 hs_spec.2.2

private lemma pair_4c_upper {a m K R : ℕ} {c₁ c₂ : ℤ}
    (ha : 3 ≤ a) (hm : 4 ≤ m) (hpar : a % 2 = m % 2)
    (hc₁ : c₁ < -(((a : ℤ) + m - 3 + 3) * (a - 2)))
    (hK : (K : ℤ) = (a : ℤ) + m - 3 - c₁)
    (hR : (R : ℤ) = (a : ℤ) + m - 3 - c₂ + 1)
    (hc2_lo : ((a : ℤ) + m - 3 + 3) * c₁ - ((a : ℤ) + m - 3) * ((a : ℤ) + m - 3 + 2) < c₂)
    (hc2_hi : c₂ < ((a : ℤ) + m - 3 + 2) * c₁ - ((a : ℤ) + m - 3) * ((a : ℤ) + m - 3 + 1)) :
    radoGood m a {c₁, c₂} R := by
  set ap := a + m - 3
  set a' : ℤ := (a : ℤ) + m - 3
  have hap_ge : 4 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = a' := by dsimp [ap, a']; omega
  have hKa : a ≤ K := by
    have : (a : ℤ) ≤ (K : ℤ) := by nlinarith
    exact_mod_cast this
  have hK_big : ap * (a - 1) + 1 ≤ K := by
    have h1' : ((ap * (a - 1) + 1 : ℕ) : ℤ) ≤ (K : ℤ) := by
      have : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
      push_cast; nlinarith
    exact_mod_cast h1'
  have hR_lo : (ap + 2) * K + 2 ≤ R := by
    have h1' : (((ap + 2) * K + 2 : ℕ) : ℤ) ≤ (R : ℤ) := by
      push_cast; nlinarith only [hR, hap_cast, hK, hc2_hi]
    exact_mod_cast h1'
  have hR_hi : R ≤ (ap + 3) * K := by
    have h1' : (R : ℤ) ≤ (((ap + 3) * K : ℕ) : ℤ) := by
      push_cast; nlinarith only [hR, hap_cast, hK, hc2_lo]
    exact_mod_cast h1'
  by_contra hnot
  rw [not_radoGood_iff_exists_avoids] at hnot
  obtain ⟨col, h1, hav_all⟩ := hnot
  have hav1 := hav_all c₁ (by simp)
  have hav2 := hav_all c₂ (by simp)
  by_cases hmono : ∀ t, 1 ≤ t → t ≤ K → col t = true
  · exact mono_contradiction_4c ha hm hK hKa hR hc2_lo hc2_hi hav1 hav2 hmono
  · push Not at hmono
    have hex : ∃ s, 1 ≤ s ∧ s ≤ K ∧ col s = false := by
      obtain ⟨t, ht1, ht2, hct⟩ := hmono
      exact ⟨t, ht1, ht2, by cases h : col t <;> simp_all⟩
    classical
    let s := Nat.find hex
    have hs_spec : 1 ≤ s ∧ s ≤ K ∧ col s = false := Nat.find_spec hex
    have hs2 : 2 ≤ s := by
      by_contra hlt; have : s = 1 := by omega
      rw [this] at hs_spec; rw [h1] at hs_spec; exact Bool.false_ne_true hs_spec.2.2.symm
    have hred : ∀ t, 1 ≤ t → t ≤ s - 1 → col t = true := by
      intro t ht1 ht2
      by_contra hne
      have hfalse : col t = false := by cases h : col t <;> simp_all
      exact Nat.find_min hex (by omega) ⟨ht1, by omega, hfalse⟩
    by_cases hs3 : 3 ≤ s
    · by_cases hZ_le : 3 * K + ap * (s - 1) + 1 ≤ R
      · exact m_ge_4_s_ge_3_contradiction ha hm hK hs3 hs_spec.2.1 hZ_le hav1 hred hs_spec.2.2
      · have hs_large : (ap - 1) * K < ap * (s - 1) := by
          have h1' : (ap + 2) * K = 3 * K + (ap - 1) * K := by
            have : ap + 2 = 3 + (ap - 1) := by omega
            rw [this, Nat.add_mul]
          omega
        have hs_ge_a : a ≤ s - 1 := by
          have h3 : 3 ≤ ap - 1 := by omega
          have hlt : ap * (a - 1) < ap * (s - 1) := by nlinarith only [hs_large, hK_big, h3]
          have : a - 1 < s - 1 := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
          omega
        have hap1 : ((m - 2 : ℕ) : ℤ) + (a : ℤ) = a' + 1 := by dsimp [a']; omega
        have hap0 : ((m - 3 : ℕ) : ℤ) + (a : ℤ) = a' := by dsimp [a']; omega
        have hs_le_R : s ≤ R := by
          have := hs_spec.2.1; nlinarith only [this, hR_lo, hap_ge]
        have hs1_le_R : s - 1 ≤ R := by omega
        have hR_blue : col R = false := by
          have h := avoids_of_mono_all hav2 1 1 R ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
            ⟨by omega, le_rfl⟩ rfl (by push_cast; linarith only [hR, hap1])
          rw [h1] at h; simpa using h
        let hiB := (ap + 1) * (s - 1) + K - ap
        have hhiB_cast : (hiB : ℤ) = (a' + 1) * (s - 1 : ℕ) - c₁ := by
          have h1s : 1 ≤ s - 1 := by omega
          have hle : ap ≤ (ap + 1) * (s - 1) + K := by nlinarith only [hap_ge, h1s]
          dsimp [hiB]; rw [Nat.cast_sub hle]; push_cast; nlinarith only [hap_cast, hK]
        have hhiB_le : hiB ≤ R := by
          have : (hiB : ℤ) ≤ (R : ℤ) := by
            have hR_lo' : (((ap + 2) * K + 2 : ℕ) : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR_lo
            have hsK : ((s - 1 : ℕ) : ℤ) ≤ K := by
              have := hs_spec.2.1; exact_mod_cast (show s - 1 ≤ K by omega)
            push_cast at hR_lo' ⊢
            nlinarith only [hhiB_cast, hR_lo', hap_cast, hK, hsK, hap_ge]
          exact_mod_cast this
        have hblue_IB : ∀ t, K + 1 ≤ t → t ≤ hiB → col t = false := by
          intro t ht1 ht2
          have hlo : ((m - 2 : ℕ) : ℤ) * (1 : ℕ) + (a : ℤ) * (1 : ℕ) - c₁ ≤ t := by
            push_cast; nlinarith only [ht1, hap1, hK]
          have hhi : (t : ℤ) ≤
              ((m - 2 : ℕ) : ℤ) * (s - 1 : ℕ) + (a : ℤ) * (s - 1 : ℕ) - c₁ := by
            have ht2' : (t : ℤ) ≤ (hiB : ℤ) := by exact_mod_cast ht2
            nlinarith only [ht2', hhiB_cast, hap1]
          have := avoids_interval ha (by omega) hav1 le_rfl hs1_le_R (by omega) hred
            ⟨by omega, ht2.trans hhiB_le⟩ hlo hhi
          simpa using this
        have hR_red : col R = true := by
          have hlo : ((K + 1 : ℕ) : ℤ) + ((m - 3 : ℕ) : ℤ) * s + (a : ℤ) * s - c₁ ≤ R := by
            have hR_lo' : (((ap + 2) * K + 2 : ℕ) : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR_lo
            have hsK : (s : ℤ) ≤ K := by exact_mod_cast hs_spec.2.1
            push_cast at hR_lo' ⊢
            nlinarith only [hR_lo', hap0, hap_cast, hK, hsK, hap_ge]
          have hhi : (R : ℤ) ≤ (hiB : ℤ) + ((m - 3 : ℕ) : ℤ) * s + (a : ℤ) * s - c₁ := by
            have h3' : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
            have h4' : (a' - 1) * (K : ℤ) < a' * ((s - 1 : ℕ) : ℤ) := by
              have hsub1 : ((ap - 1 : ℕ) : ℤ) = a' - 1 := by omega
              have hcast : (((ap - 1) * K : ℕ) : ℤ) < ((ap * (s - 1) : ℕ) : ℤ) := by
                exact_mod_cast hs_large
              push_cast at hcast; rw [hsub1, hap_cast] at hcast; linarith
            have hR_hi' : (R : ℤ) ≤ (a' + 3) * K := by
              have : (R : ℤ) ≤ (((ap + 3) * K : ℕ) : ℤ) := by exact_mod_cast hR_hi
              push_cast at this; rw [hap_cast] at this; linarith
            have ha'4 : (4 : ℤ) ≤ a' := by rw [← hap_cast]; exact_mod_cast hap_ge
            have hK_ge_a' : a' ≤ (K : ℤ) := by nlinarith only [hap_ge, hap_cast, hK, hc₁, ha]
            nlinarith only [hR_hi', hhiB_cast, h3', h4', hap0, hap_cast, hK, ha'4, hK_ge_a']
          have := avoids_one_interval (by omega) hav1 (by omega) hhiB_le
            ⟨by omega, hs_le_R⟩ hblue_IB hs_spec.2.2 ⟨by omega, le_rfl⟩ hlo hhi
          simpa using this
        rw [hR_blue] at hR_red; exact Bool.false_ne_true hR_red
    · have hs_eq : s = 2 := by omega
      rw [hs_eq] at hs_spec
      exact m_ge_4_s_eq_2_contradiction ha hm hpar hc₁ hK
        (by change (ap + 2) * K + 1 ≤ R; omega) hav1 h1 hs_spec.2.2

/-- **Theorem 6**: let `a ≥ 3`, `m ≥ 4` have the same parity, `a' = a + m - 3` and
`c₁ < -(a' + 3)(a - 2)`. For `c₂ ≤ c₁` (the range covered by the paper's four
cases),
(4a) `R(c₁, c₂) = (a' + 3)(a' - c₁) + 1` if `c₁ - a' ≤ c₂`;
(4b) `(a' + 2)(a' - c₁) + 1` if `(a' + 2)c₁ - a'(a' + 1) ≤ c₂ < c₁ - a'`;
(4c) `(a' - c₂) + 1` if `(a' + 3)c₁ - a'(a' + 2) < c₂ < (a' + 2)c₁ - a'(a' + 1)`;
(4d) `(a' + 3)(a' - c₁) + 1` if `c₂ ≤ (a' + 3)c₁ - a'(a' + 2)`.

Source: Srashti Dwivedi and Amitabha Tripathi, "On the Two-Color Disjunctive
Rado Number for the Equations `∑_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c_j`,
`j = 1, 2`", INTEGERS 25 (2025), Article A108, Theorem 6. -/
theorem isLeast_disjRadoSet_pair (a m : ℕ) (c₁ c₂ : ℤ) (ha : 3 ≤ a) (hm : 4 ≤ m)
    (hpar : a % 2 = m % 2) (hc₁ : c₁ < -(((a : ℤ) + m - 3 + 3) * (a - 2))) (hc₂ : c₂ ≤ c₁) :
    let a' : ℤ := a + m - 3
    (c₁ - a' ≤ c₂ →
        IsLeast (disjRadoSet m a {c₁, c₂}) ((a' + 3) * (a' - c₁) + 1).toNat) ∧
      ((a' + 2) * c₁ - a' * (a' + 1) ≤ c₂ → c₂ < c₁ - a' →
        IsLeast (disjRadoSet m a {c₁, c₂}) ((a' + 2) * (a' - c₁) + 1).toNat) ∧
      ((a' + 3) * c₁ - a' * (a' + 2) < c₂ → c₂ < (a' + 2) * c₁ - a' * (a' + 1) →
        IsLeast (disjRadoSet m a {c₁, c₂}) (a' - c₂ + 1).toNat) ∧
      (c₂ ≤ (a' + 3) * c₁ - a' * (a' + 2) →
        IsLeast (disjRadoSet m a {c₁, c₂}) ((a' + 3) * (a' - c₁) + 1).toNat) := by
  intro a'
  set ap := a + m - 3
  have hap_ge : 4 ≤ ap := by omega
  have hap_cast : (ap : ℤ) = a' := by dsimp [ap, a']; omega
  let K : ℕ := (a' - c₁).toNat
  have hK : (K : ℤ) = (a : ℤ) + m - 3 - c₁ := by
    apply Int.toNat_of_nonneg; dsimp [a']; nlinarith
  have hKa : a ≤ K := by
    have : (a : ℤ) ≤ (K : ℤ) := by nlinarith
    exact_mod_cast this
  have hgood_single : radoGood m a {c₁, c₂} (((a' + 3) * (a' - c₁) + 1).toNat) := by
    have hs := (isLeast_disjRadoSet_single a m c₁ ha (by omega) hpar (Or.inr ⟨hm, hc₁⟩)).1.2
    intro col
    obtain ⟨d, hd, x, y, z, hx, hy, hz, hxy, hcz, he⟩ := hs col
    rw [Finset.mem_singleton.mp hd] at he
    exact ⟨c₁, by simp, x, y, z, hx, hy, hz, hxy, hcz, he⟩
  have hR3_eq : ((a' + 3) * (a' - c₁) + 1).toNat = (ap + 3) * K + 1 := by
    have hcast : (((a' + 3) * (a' - c₁) + 1).toNat : ℤ) = (((ap + 3) * K + 1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by nlinarith only [hap_ge, hap_cast, hK, hKa, ha])]
      push_cast; nlinarith only [hap_cast, hK]
    exact_mod_cast hcast
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (4a): c₁ - a' ≤ c₂
    intro hc2_lo
    refine ⟨⟨by rw [hR3_eq]; omega, hgood_single⟩, ?_⟩
    intro R' hR'
    by_contra hlt
    rw [hR3_eq] at hlt
    have hle : R' ≤ (ap + 3) * K := by omega
    have hnot : ¬ radoGood m a {c₁, c₂} R' := by
      rw [not_radoGood_iff_exists_avoids]
      refine ⟨fun n => decide (n ≤ K ∨ (a + m - 3 + 2) * K < n),
        by simp [show 1 ≤ K by omega], fun d hd => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact avoids_three_block_gen ha (by omega) hK (by omega) (by omega) le_rfl hle
      · exact avoids_three_block_gen ha (by omega) hK (by omega) hc2_lo hc₂ hle
    exact hnot hR'.2
  · -- (4b): (a' + 2) * c₁ - a' * (a' + 1) ≤ c₂ < c₁ - a'
    intro hc2_lo hc2_hi
    have hR2_eq : ((a' + 2) * (a' - c₁) + 1).toNat = (ap + 2) * K + 1 := by
      have hcast : (((a' + 2) * (a' - c₁) + 1).toNat : ℤ) = (((ap + 2) * K + 1 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by nlinarith only [hap_ge, hap_cast, hK, hKa, ha])]
        push_cast; nlinarith only [hap_cast, hK]
      exact_mod_cast hcast
    rw [hR2_eq]
    refine ⟨⟨by omega, pair_4b_upper ha hm hpar hc₁ hK hc2_lo hc2_hi⟩, ?_⟩
    intro R' hR'
    by_contra hlt
    have hle : R' ≤ (ap + 2) * K := by omega
    have hnot : ¬ radoGood m a {c₁, c₂} R' := by
      rw [not_radoGood_iff_exists_avoids]
      refine ⟨fun n => decide (n ≤ K), by simp [show 1 ≤ K by omega], fun d hd => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      have hav_full : avoids m a d ((ap + 2) * K) (fun n => decide (n ≤ K)) := by
        rcases hd with rfl | rfl
        · exact avoids_two_block ha (by omega) hK le_rfl
        · exact avoids_two_block ha (by omega) hK hc₂
      intro x y z hx hy hz hxy he
      exact hav_full x y z (fun i => ⟨(hx i).1, (hx i).2.trans hle⟩)
        ⟨hy.1, hy.2.trans hle⟩ ⟨hz.1, hz.2.trans hle⟩ hxy he
    exact hnot hR'.2
  · -- (4c): (a' + 3) * c₁ - a' * (a' + 2) < c₂ < (a' + 2) * c₁ - a' * (a' + 1)
    intro hc2_lo hc2_hi
    set R := (a' - c₂ + 1).toNat
    have hR : (R : ℤ) = a' - c₂ + 1 :=
      Int.toNat_of_nonneg (by nlinarith only [hap_ge, hap_cast, hK, hc2_hi, hKa, ha])
    have hR_lo : (ap + 2) * K + 2 ≤ R := by
      have h1' : (((ap + 2) * K + 2 : ℕ) : ℤ) ≤ (R : ℤ) := by
        push_cast; nlinarith only [hR, hap_cast, hK, hc2_hi]
      exact_mod_cast h1'
    have hR_hi : R ≤ (ap + 3) * K := by
      have h1' : (R : ℤ) ≤ (((ap + 3) * K : ℕ) : ℤ) := by
        push_cast; nlinarith only [hR, hap_cast, hK, hc2_lo]
      exact_mod_cast h1'
    refine ⟨⟨by omega, pair_4c_upper ha hm hpar hc₁ hK hR hc2_lo hc2_hi⟩, ?_⟩
    intro R' hR'
    by_contra hlt
    have hle : R' ≤ R - 1 := by omega
    have hle3 : R' ≤ (ap + 3) * K := by omega
    have hnot : ¬ radoGood m a {c₁, c₂} R' := by
      rw [not_radoGood_iff_exists_avoids]
      refine ⟨fun n => decide (n ≤ K ∨ (a + m - 3 + 2) * K < n),
        by simp [show 1 ≤ K by omega], fun d hd => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact avoids_three_block_gen ha (by omega) hK (by omega) (by omega) le_rfl hle3
      · exact avoids_of_lt_min (by omega) (by omega)
    exact hnot hR'.2
  · -- (4d): c₂ ≤ (a' + 3) * c₁ - a' * (a' + 2)
    intro hc2_hi
    refine ⟨⟨by rw [hR3_eq]; omega, hgood_single⟩, ?_⟩
    intro R' hR'
    by_contra hlt
    rw [hR3_eq] at hlt
    have hle : R' ≤ (ap + 3) * K := by omega
    have hnot : ¬ radoGood m a {c₁, c₂} R' := by
      rw [not_radoGood_iff_exists_avoids]
      refine ⟨fun n => decide (n ≤ K ∨ (a + m - 3 + 2) * K < n),
        by simp [show 1 ≤ K by omega], fun d hd => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd1 | hd2
      · rw [hd1]; exact avoids_three_block_gen ha (by omega) hK (by omega) (by omega) le_rfl hle
      · rw [hd2]
        have hlt_min : (R' : ℤ) < (a : ℤ) + m - 3 + 1 - c₂ := by
          have h1' : (R' : ℤ) ≤ (((ap + 3) * K : ℕ) : ℤ) := by exact_mod_cast hle
          push_cast at h1'; nlinarith only [h1', hap_cast, hK, hc2_hi]
        exact avoids_of_lt_min (by omega) hlt_min
    exact hnot hR'.2

end MathlibExt.Combinatorics.DisjunctiveRadoWanted
