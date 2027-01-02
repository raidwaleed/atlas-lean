/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.Area

/-!
# Convex sequences and tropical sums

Identities for sequences with nondecreasing increments: their trapezoid sums and their minimum
against a linear function, in terms of the increments. The left trapezoid sums of the Newton
polygons of two supports and of their Minkowski sum, through the increments of the left
boundaries.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open scoped Pointwise

section Sequences

/-- The increment `l (i + 1) - l i` of a real sequence `l` at the index `i`. -/
def incr (l : ℕ → ℝ) (i : ℕ) : ℝ := l (i + 1) - l i

-- Trapezoid sum of a sequence with nondecreasing increments, through its increments.
private theorem trapezoid_eq (l : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ i j, i ≤ j → j < m → incr l i ≤ incr l j) :
    ∑ i ∈ Finset.range m, (l i + l (i + 1)) / 2 =
      m * l m + (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, min (-incr l i) (-incr l j)) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun i j hij hj ↦ hmono i j hij (by omega)
    have hmin : ∀ i ∈ Finset.range m, min (-incr l i) (-incr l m) = -incr l m := fun i hi ↦
      min_eq_right (neg_le_neg (hmono i m (Finset.mem_range.mp hi).le (by omega)))
    have hmin' : ∀ j ∈ Finset.range m, min (-incr l m) (-incr l j) = -incr l m := fun j hj ↦
      min_eq_left (neg_le_neg (hmono j m (Finset.mem_range.mp hj).le (by omega)))
    rw [Finset.sum_range_succ, ih']
    simp only [Finset.sum_range_succ]
    rw [Finset.sum_congr rfl fun i hi ↦ (show ∑ j ∈ Finset.range m, min (-incr l i) (-incr l j)
      + min (-incr l i) (-incr l m) = ∑ j ∈ Finset.range m, min (-incr l i) (-incr l j)
      + -incr l m by rw [hmin i hi])]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl hmin']
    simp only [Finset.sum_const, Finset.card_range, min_self, nsmul_eq_mul, incr]
    push_cast
    ring

-- The minimum of a sequence with nondecreasing increments against a linear function.
private theorem inf_eq_sum_min (l : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ i j, i ≤ j → j < m → incr l i ≤ incr l j) (γ : ℝ) :
    (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ l k + k * γ) - l m =
      ∑ i ∈ Finset.range m, min (-incr l i) γ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun i j hij hj ↦ hmono i j hij (by omega)
    set f : ℕ → ℝ := fun k ↦ l k + k * γ
    set M := (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one f
    have key : (Finset.range (m + 1 + 1)).inf' Finset.nonempty_range_add_one f =
        min M (f (m + 1)) :=
      (Finset.inf'_congr _ Finset.range_add_one fun _ _ ↦ rfl).trans
        ((Finset.inf'_insert _ _).trans (min_comm _ _))
    rw [key, Finset.sum_range_succ, ← ih']
    have hMm : M ≤ f m := Finset.inf'_le f (by simp)
    have hl : l (m + 1) = l m + incr l m := by simp [incr]
    rcases le_or_gt (-incr l m) γ with h | h
    · rw [min_eq_left h, min_eq_left]
      · rw [hl]; ring
      · simp only [f] at hMm ⊢
        rw [hl]
        push_cast
        linarith
    · rw [min_eq_right h.le]
      have hall : ∀ i ∈ Finset.range m, min (-incr l i) γ = γ := fun i hi ↦
        min_eq_right ((h.trans_le (neg_le_neg (hmono i m (Finset.mem_range.mp hi).le
          (by omega)))).le)
      have hM : M - l m = m * γ := by
        rw [ih', Finset.sum_congr rfl hall]
        simp
      rw [min_eq_right]
      · simp only [f]
        rw [hl, hM]
        push_cast
        ring
      · simp only [f]
        rw [hl]
        push_cast
        linarith

-- Pair sums of minima are additive when the tropical sums are.
private theorem pair_sum {ι κ μ : Type*} (s₁ : Finset ι) (s₂ : Finset κ) (s₃ : Finset μ) (x : ι → ℝ)
    (y : κ → ℝ) (z : μ → ℝ)
    (h : ∀ γ, ∑ k ∈ s₃, min (z k) γ = ∑ i ∈ s₁, min (x i) γ + ∑ j ∈ s₂, min (y j) γ) :
    ∑ k ∈ s₃, ∑ k' ∈ s₃, min (z k) (z k') =
      ∑ i ∈ s₁, ∑ i' ∈ s₁, min (x i) (x i') + 2 * ∑ i ∈ s₁, ∑ j ∈ s₂, min (x i) (y j) +
        ∑ j ∈ s₂, ∑ j' ∈ s₂, min (y j) (y j') := by
  have h' (t : ℝ) : ∑ k ∈ s₃, min t (z k) = ∑ i ∈ s₁, min t (x i) + ∑ j ∈ s₂, min t (y j) := by
    simp only [min_comm t, h]
  simp only [h', Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := s₃) (t := s₂)]
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := s₁) (t := s₁), Finset.sum_comm (s := s₂) (t := s₁),
    Finset.sum_comm (s := s₂) (t := s₂)]
  simp only [min_comm (y _) (x _)]
  ring

end Sequences

section Boundary

variable {S : Finset (Fin 2 → ℤ)}

/-- The height `hi S - lo S` of a nonempty support `S`, as a natural number. -/
def hgt (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) : ℕ := (hi S hS - lo S hS).toNat

/-- The height of a nonempty support `S`, as an integer, is `hi S - lo S`. -/
theorem hgt_cast (hS : S.Nonempty) : (hgt S hS : ℤ) = hi S hS - lo S hS :=
  Int.toNat_of_nonneg (by linarith [lo_le_hi hS])

/-- The left boundary of the Newton polygon of a nonempty support `S` at the height `lo S + k`, for
a natural number `k`. -/
def lam (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (k : ℕ) : ℝ := leftB S ((lo S hS : ℝ) + k)

/-- The minimum of `u_0 + (u_1 - lo S) γ` over the exponents `u` of a nonempty support `S`, for a
real number `γ`. -/
def phi (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (γ : ℝ) : ℝ :=
  S.inf' hS fun u ↦ (u 0 : ℝ) + ((u 1 - lo S hS : ℤ) : ℝ) * γ

/-- The least first coordinate among the exponents of a nonempty support `S` at its highest height
`hi S`, as a real number. -/
def topMin (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) : ℝ :=
  (S.filter fun u ↦ u 1 = hi S hS).inf' (by
    obtain ⟨u, hu, h⟩ := exists_mem_hi hS
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩) fun u ↦ (u 0 : ℝ)

private theorem lam_mem (hS : S.Nonempty) {k : ℕ} (hk : k ≤ hgt S hS) :
    (lo S hS : ℝ) + k ∈ Set.Icc (lo S hS : ℝ) (hi S hS) := by
  have := hgt_cast hS
  have hk' : (k : ℤ) ≤ hi S hS - lo S hS := by omega
  constructor
  · linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have : ((k : ℤ) : ℝ) ≤ ((hi S hS - lo S hS : ℤ) : ℝ) := by exact_mod_cast hk'
    push_cast at this
    linarith

-- The samples of the left boundary have nondecreasing increments.
private theorem incr_lam_mono (hS : S.Nonempty) :
    ∀ i j, i ≤ j → j < hgt S hS → incr (lam S hS) i ≤ incr (lam S hS) j := by
  intro i j hij hj
  refine monotoneOn_of_le_add_one (f := incr (lam S hS)) (Set.ordConnected_Iio (a := hgt S hS))
    (fun i _ _ (hi : i + 1 < hgt S hS) ↦ ?_) (hij.trans_lt hj) hj hij
  have h := secant_le_of_convexOn (convexOn_leftB hS) (lam_mem hS (k := i) (by omega))
    (lam_mem hS (k := i + 2) (by omega)) (y := (lo S hS : ℝ) + (i + 1 : ℕ))
    (by push_cast; linarith) (by push_cast; linarith)
  simp only [incr, lam] at h ⊢
  push_cast at h ⊢
  have e : ((lo S hS : ℝ) + (i + 1 + 1)) = (lo S hS : ℝ) + (i + 2) := by ring
  rw [e]
  nlinarith

-- The minimum of a linear function on the support is attained on the left boundary.
private theorem phi_eq_inf (hS : S.Nonempty) (γ : ℝ) :
    phi S hS γ = (Finset.range (hgt S hS + 1)).inf' Finset.nonempty_range_add_one
      (fun k ↦ lam S hS k + k * γ) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun k hk ↦ ?_
    have hmem := leftB_point_mem hS (lam_mem hS (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hconv : Convex ℝ {p : Fin 2 → ℝ | phi S hS γ ≤ p 0 + (p 1 - lo S hS) * γ} := by
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
      have h1 := mul_le_mul_of_nonneg_left hp ha
      have h2 := mul_le_mul_of_nonneg_left hq hb
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith
    have hsub : newtonPolygon S ⊆ {p : Fin 2 → ℝ | phi S hS γ ≤ p 0 + (p 1 - lo S hS) * γ} := by
      apply convexHull_min _ hconv
      rintro _ ⟨u, hu, rfl⟩
      simp only [Set.mem_ofPred_eq]
      have := Finset.inf'_le (fun u : Fin 2 → ℤ ↦ (u 0 : ℝ) + ((u 1 - lo S hS : ℤ) : ℝ) * γ) hu
      unfold phi
      push_cast at this ⊢
      exact this
    have := hsub hmem
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    simp only [lam]
    linarith
  · refine Finset.le_inf' _ _ fun u hu ↦ ?_
    set k := (u 1 - lo S hS).toNat
    have hk : (k : ℤ) = u 1 - lo S hS := Int.toNat_of_nonneg (by linarith [lo_le hS hu])
    have hkm : k ≤ hgt S hS := by
      have := hgt_cast hS
      have := le_hi hS hu
      omega
    have h1 := Finset.inf'_le (fun k : ℕ ↦ lam S hS k + k * γ)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
    have hk' : (k : ℝ) = u 1 - lo S hS := by exact_mod_cast hk
    have h2 : lam S hS k ≤ u 0 := by
      rw [lam, hk', add_sub_cancel]
      exact leftB_le (cast_mem_newtonPolygon S hu)
    push_cast
    rw [← hk']
    linarith

-- The left boundary at the top height is the leftmost exponent of the top row.
private theorem lam_hgt (hS : S.Nonempty) : lam S hS (hgt S hS) = topMin S hS := by
  have htop : (lo S hS : ℝ) + (hgt S hS : ℕ) = hi S hS := by exact_mod_cast (by
    linarith [hgt_cast hS] : lo S hS + (hgt S hS : ℤ) = hi S hS)
  simp only [lam, htop]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun u hu ↦ ?_
    rw [Finset.mem_filter] at hu
    have := leftB_le (cast_mem_newtonPolygon S hu.1)
    have e : ((u 1 : ℤ) : ℝ) = (hi S hS : ℝ) := by exact_mod_cast hu.2
    simp only [e] at this
    exact this
  · have hconv : Convex ℝ
        {p : Fin 2 → ℝ | p 1 ≤ hi S hS ∧ (p 1 = hi S hS → topMin S hS ≤ p 0)} := by
      rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
      obtain rfl : b = 1 - a := by linarith
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, fun h ↦ ?_⟩
      have h1 : a * (hi S hS - p 1) = 0 := by nlinarith
      have h2 : (1 - a) * (hi S hS - q 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h1 with h1 | h1 <;> rcases mul_eq_zero.mp h2 with h2 | h2
      · linarith
      · simpa [h1] using hq' (by linarith)
      · simpa [show a = 1 by linarith] using hp' (by linarith)
      · nlinarith [hp' (by linarith), hq' (by linarith)]
    refine (convexHull_min ?_ hconv
      (leftB_point_mem hS ⟨by exact_mod_cast lo_le_hi hS, le_rfl⟩)).2 rfl
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨Int.cast_le.mpr (le_hi hS hu), fun h ↦ Finset.inf'_le _
      (Finset.mem_filter.mpr ⟨hu, Int.cast_injective h⟩)⟩

-- The trapezoid sum of the left boundary through its increments.
private theorem Lsum_eq (hS : S.Nonempty) :
    Lsum S hS = hgt S hS * lam S hS (hgt S hS) + (∑ i ∈ Finset.range (hgt S hS),
      ∑ j ∈ Finset.range (hgt S hS), min (-incr (lam S hS) i) (-incr (lam S hS) j)) / 2 := by
  rw [← trapezoid_eq _ _ (incr_lam_mono hS), Lsum, Int.Ico_eq_finset_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [lam, add_assoc]

end Boundary

section Minkowski

variable {A B : Finset (Fin 2 → ℤ)}

/-- Let `α` be a linearly ordered additive commutative group whose addition is monotone, let `A` and
`B` be nonempty finite subsets of `ℤ²`, and let `f`, `g`, `h` be functions `ℤ² → α` with
`h (u + v) = f u + g v` for all `u ∈ A` and `v ∈ B`. Then the minimum of `h` over `A + B` is the
minimum of `f` over `A` plus the minimum of `g` over `B`. -/
private theorem inf'_add {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (hA : A.Nonempty) (hB : B.Nonempty) {f g h : (Fin 2 → ℤ) → α}
    (hadd : ∀ u ∈ A, ∀ v ∈ B, h (u + v) = f u + g v) :
    (A + B).inf' (hA.add hB) h = A.inf' hA f + B.inf' hB g := by
  apply le_antisymm
  · obtain ⟨u, hu, hu'⟩ := A.exists_mem_eq_inf' hA f
    obtain ⟨v, hv, hv'⟩ := B.exists_mem_eq_inf' hB g
    rw [hu', hv', ← hadd u hu v hv]
    exact Finset.inf'_le _ (Finset.add_mem_add hu hv)
  · refine Finset.le_inf' _ _ fun w hw ↦ ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hw
    rw [hadd u hu v hv]
    exact add_le_add (Finset.inf'_le _ hu) (Finset.inf'_le _ hv)

private theorem lo_add (hA : A.Nonempty) (hB : B.Nonempty) :
    lo (A + B) (hA.add hB) = lo A hA + lo B hB := by
  simp only [lo, Finset.min'_eq_inf', Finset.inf'_image]
  exact inf'_add hA hB fun _ _ _ _ ↦ rfl

private theorem hi_add (hA : A.Nonempty) (hB : B.Nonempty) :
    hi (A + B) (hA.add hB) = hi A hA + hi B hB := by
  simp only [hi, Finset.max'_eq_sup', Finset.sup'_image]
  exact inf'_add (α := ℤᵒᵈ) hA hB fun _ _ _ _ ↦ rfl

private theorem hgt_add (hA : A.Nonempty) (hB : B.Nonempty) :
    hgt (A + B) (hA.add hB) = hgt A hA + hgt B hB := by
  have h1 := hgt_cast hA
  have h2 := hgt_cast hB
  have h3 := hgt_cast (hA.add hB)
  rw [lo_add hA hB, hi_add hA hB] at h3
  omega

private theorem phi_add (hA : A.Nonempty) (hB : B.Nonempty) (γ : ℝ) :
    phi (A + B) (hA.add hB) γ = phi A hA γ + phi B hB γ := by
  refine inf'_add hA hB fun u _ v _ ↦ ?_
  simp only [lo_add hA hB, Pi.add_apply]
  push_cast
  ring

private theorem topMin_add (hA : A.Nonempty) (hB : B.Nonempty) :
    topMin (A + B) (hA.add hB) = topMin A hA + topMin B hB := by
  have hfilter : (A + B).filter (fun u ↦ u 1 = hi (A + B) (hA.add hB)) =
      (A.filter fun u ↦ u 1 = hi A hA) + B.filter fun u ↦ u 1 = hi B hB := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_add, hi_add hA hB]
    constructor
    · rintro ⟨⟨u, hu, v, hv, rfl⟩, h⟩
      rw [Pi.add_apply] at h
      have := le_hi hA hu
      have := le_hi hB hv
      exact ⟨u, ⟨hu, by omega⟩, v, ⟨hv, by omega⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hu1⟩, v, ⟨hv, hv1⟩, rfl⟩
      exact ⟨⟨u, hu, v, hv, rfl⟩, by rw [Pi.add_apply, hu1, hv1]⟩
  simp only [topMin, hfilter]
  exact inf'_add _ _ fun u _ v _ ↦ by simp

/-- For a nonempty support `S` and a real number `γ`, the sum over `0 ≤ i < hgt S` of the minimum of
`γ` and the negated increment `lam S i - lam S (i + 1)` of the left boundary is
`phi S γ - topMin S`. -/
theorem sum_min_incr (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (γ : ℝ) :
    ∑ i ∈ Finset.range (hgt S hS), min (-incr (lam S hS) i) γ = phi S hS γ - topMin S hS := by
  rw [← inf_eq_sum_min _ _ (incr_lam_mono hS), phi_eq_inf, lam_hgt]

/-- **Left trapezoid sums of a Minkowski sum.** For nonempty supports `A` and `B`, the number
`Lsum (A + B) - Lsum A - Lsum B` equals `hgt B * topMin A + hgt A * topMin B` plus the sum, over
`0 ≤ i < hgt A` and `0 ≤ j < hgt B`, of the minimum of the negated increments
`lam A i - lam A (i + 1)` and `lam B j - lam B (j + 1)` of the two left boundaries. -/
theorem Lsum_add (hA : A.Nonempty) (hB : B.Nonempty) :
    Lsum (A + B) (hA.add hB) - Lsum A hA - Lsum B hB =
      hgt B hB * topMin A hA + hgt A hA * topMin B hB +
        ∑ i ∈ Finset.range (hgt A hA), ∑ j ∈ Finset.range (hgt B hB),
          min (-incr (lam A hA) i) (-incr (lam B hB) j) := by
  have hpair := pair_sum (Finset.range (hgt A hA)) (Finset.range (hgt B hB))
    (Finset.range (hgt (A + B) (hA.add hB))) (fun i ↦ -incr (lam A hA) i)
    (fun j ↦ -incr (lam B hB) j) (fun k ↦ -incr (lam (A + B) (hA.add hB)) k) (fun γ ↦ by
      rw [sum_min_incr, sum_min_incr, sum_min_incr, phi_add hA hB, topMin_add hA hB]
      ring)
  rw [Lsum_eq (hA.add hB), Lsum_eq hA, Lsum_eq hB, hpair, lam_hgt (hA.add hB), lam_hgt hA,
    lam_hgt hB, topMin_add hA hB, hgt_add hA hB]
  push_cast
  ring

end Minkowski

end MathlibExt.AlgebraicGeometry.Bernstein
