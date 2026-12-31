/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped InnerProductSpace

section
namespace MathlibExt.Analysis.FunctionalAnalysis.GrothendieckInequalityWanted

/-- Rademacher sign: 1 if `ω k` is true, -1 otherwise. -/
private noncomputable def radSign {d : ℕ} (k : Fin d) (ω : Fin d → Bool) : ℝ :=
  if ω k then 1 else -1

/-- Flip coordinate `k` of `ω`. -/
private def flipAt {d : ℕ} (k : Fin d) (ω : Fin d → Bool) : Fin d → Bool :=
  Function.update ω k (!(ω k))

/-- Truncation at level `M`. -/
private noncomputable def truncAt (M t : ℝ) : ℝ :=
  if |t| ≤ M then t else 0

/-- Random-sign embedding of a Euclidean vector. -/
private noncomputable def radEmbed {d : ℕ} (X : EuclideanSpace ℝ (Fin d))
    (ω : Fin d → Bool) : ℝ :=
  ∑ k, radSign k ω * X k

-- N5
private theorem truncAt_facts {M t : ℝ} (hM : 0 ≤ M) :
    |truncAt M t| ≤ M ∧ (truncAt M t)^2 ≤ t^2 ∧ (t - truncAt M t)^2 * M^2 ≤ t^4 := by
  unfold truncAt
  split_ifs with h
  · exact ⟨h, le_rfl, by rw [sub_self, zero_pow two_ne_zero, zero_mul]; positivity⟩
  · have hM2 : M^2 ≤ t^2 := sq_abs t ▸ pow_le_pow_left₀ hM (not_le.1 h).le 2
    exact ⟨by simpa using hM, by simpa using sq_nonneg t, by nlinarith [sq_nonneg t]⟩

-- N2 helpers
private theorem flipAt_involutive {d : ℕ} (k : Fin d) : Function.Involutive (flipAt k) := by
  intro ω
  simp [flipAt]

private theorem radSign_flip_self {d : ℕ} (k : Fin d) (ω : Fin d → Bool) :
    radSign k (flipAt k ω) = -radSign k ω := by
  simp [radSign, flipAt, Function.update_self]
  by_cases h : ω k <;> simp [h]

private theorem radSign_flip_ne {d : ℕ} {k l : Fin d} (hkl : l ≠ k) (ω : Fin d → Bool) :
    radSign l (flipAt k ω) = radSign l ω := by
  simp [radSign, flipAt, Function.update_of_ne hkl]

private theorem radSign_sq {d : ℕ} (k : Fin d) (ω : Fin d → Bool) :
    radSign k ω * radSign k ω = 1 := by
  simp [radSign]
  by_cases h : ω k <;> simp [h]

-- N2
private theorem radSign_flip_sum_eq_zero {d : ℕ} (k : Fin d)
    (f : (Fin d → Bool) → ℝ) (hf : ∀ ω, f (flipAt k ω) = f ω) :
    ∑ ω, f ω * radSign k ω = 0 := by
  have h := Equiv.sum_comp ((flipAt_involutive k).toPerm) (fun ω => f ω * radSign k ω)
  simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, hf, radSign_flip_self, mul_neg,
    Finset.sum_neg_distrib] at h
  linarith

/-- Let x and c be real-valued functions on a finite type, and let M be real.
If |x i| ≤ M for every i, there exists a vector ε with each entry equal to 1 or -1 such that
|∑ i, x i * c i| ≤ M * |∑ i, ε i * c i|. -/
private theorem exists_sign_abs_sum_mul_le {ι : Type*} [Fintype ι] {M : ℝ} (x c : ι → ℝ)
    (hx : ∀ i, |x i| ≤ M) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ |∑ i, x i * c i| ≤ M * |∑ i, ε i * c i| := by
  refine ⟨fun i => if 0 ≤ c i then 1 else -1, fun i => by dsimp only; split_ifs <;> simp, ?_⟩
  have hεc : ∀ i, (if 0 ≤ c i then 1 else -1) * c i = |c i| := fun i => by
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
  simp only [hεc]
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _ : 0 ≤ ∑ i, |c i|), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)

-- N1 (part2)
private theorem abs_bilinear_le_sq_mul_of_sign_bound
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {M β : ℝ}
    (hsign : ∀ (ε : Fin m → ℝ) (δ : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) → (∀ j, δ j = 1 ∨ δ j = -1) →
      |∑ i : Fin m, ∑ j : Fin n, A i j * ε i * δ j| ≤ β)
    (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ j, |b j| ≤ M) :
    |∑ i : Fin m, ∑ j : Fin n, A i j * a i * b j| ≤ M^2 * β := by
  -- For `m = 0` both sides are trivial; otherwise `0 ≤ |a 0| ≤ M`.
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hβ : 0 ≤ β := by
      have h := hsign (fun _ => 1) (fun _ => 1) (fun i => Fin.elim0 i) (fun _ => Or.inl rfl)
      rwa [Fin.sum_univ_zero, abs_zero] at h
    rw [Fin.sum_univ_zero, abs_zero]
    exact mul_nonneg (sq_nonneg M) hβ
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha ⟨0, hm⟩)
  obtain ⟨ε, hε, h1⟩ := exists_sign_abs_sum_mul_le a (fun i => ∑ j, A i j * b j) ha
  obtain ⟨δ, hδ, h2⟩ := exists_sign_abs_sum_mul_le b (fun j => ∑ i, A i j * ε i) hb
  have e1 : ∑ i, a i * ∑ j, A i j * b j = ∑ i, ∑ j, A i j * a i * b j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ε i * ∑ j, A i j * b j = ∑ j, b j * ∑ i, A i j * ε i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ j, δ j * ∑ i, A i j * ε i = ∑ i, ∑ j, A i j * ε i * δ j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2] at h1
  rw [e3] at h2
  rw [sq, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left (hsign ε δ hε hδ) hM)) hM)

-- N3 (part3)
private theorem card_cube (d : ℕ) : (Fintype.card (Fin d → Bool) : ℝ) = (2:ℝ)^d := by
  simp [Nat.cast_pow]

-- N3: orthonormality of Rademacher functions
private theorem radSign_second_moment {d : ℕ} (s : Finset (Fin d)) (a b : Fin d → ℝ) :
    ∑ ω : Fin d → Bool, (∑ k ∈ s, radSign k ω * a k) * (∑ l ∈ s, radSign l ω * b l)
      = (2:ℝ)^d * ∑ k ∈ s, a k * b k := by
  have pair : ∀ k l, ∑ ω : Fin d → Bool, (radSign k ω * a k) * (radSign l ω * b l)
      = if k = l then (2:ℝ)^d * (a k * b k) else 0 := by
    intro k l
    split_ifs with hkl
    · subst hkl
      rw [Finset.sum_congr rfl fun ω _ => show _ = a k * b k by
        linear_combination (a k * b k) * radSign_sq k ω, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_cube]
    · rw [← radSign_flip_sum_eq_zero l (fun ω => radSign k ω * (a k * b l)) fun ω => by
        rw [radSign_flip_ne hkl]]
      exact Finset.sum_congr rfl fun ω _ => by ring
  calc ∑ ω : Fin d → Bool, (∑ k ∈ s, radSign k ω * a k) * (∑ l ∈ s, radSign l ω * b l)
        = ∑ k ∈ s, ∑ l ∈ s, ∑ ω : Fin d → Bool,
            (radSign k ω * a k) * (radSign l ω * b l) := by
          simp only [Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
      _ = (2:ℝ)^d * ∑ k ∈ s, a k * b k := by
          simp only [pair, Finset.sum_ite_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k hk => ite_eq_left hk

-- N4 (part4)
-- N4: fourth-moment Khintchine bound with constant 3
private theorem radSign_fourth_moment_le {d : ℕ} (s : Finset (Fin d)) (a : Fin d → ℝ) :
    ∑ ω : Fin d → Bool, (∑ k ∈ s, radSign k ω * a k)^4
      ≤ 3 * (2:ℝ)^d * (∑ k ∈ s, a k ^ 2)^2 := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j t hjt ih
    -- abbreviate the old sum
    set U : (Fin d → Bool) → ℝ := fun ω => ∑ k ∈ t, radSign k ω * a k
    have hUinv : ∀ ω, U (flipAt j ω) = U ω := fun ω => Finset.sum_congr rfl fun k hk => by
      rw [radSign_flip_ne fun h => hjt (by rwa [← h])]
    have odd3 := radSign_flip_sum_eq_zero j (fun ω => U ω ^ 3) fun ω => by rw [hUinv ω]
    have odd1 := radSign_flip_sum_eq_zero j U hUinv
    have sqU : ∑ ω, U ω ^ 2 = (2:ℝ)^d * ∑ k ∈ t, a k ^ 2 := by
      simpa only [sq] using radSign_second_moment t a a
    -- pointwise fourth-power expansion, by `radSign j ω * radSign j ω = 1`
    have expand : ∀ ω : Fin d → Bool, (∑ k ∈ insert j t, radSign k ω * a k)^4
        = U ω^4 + 4 * a j * (U ω^3 * radSign j ω)
          + 6 * (a j)^2 * U ω^2 + 4 * (a j)^3 * (U ω * radSign j ω) + (a j)^4 := fun ω => by
      rw [Finset.sum_insert hjt]
      linear_combination (6 * U ω^2 * a j^2 + 4 * U ω * a j^3 * radSign j ω +
        a j^4 * (radSign j ω * radSign j ω + 1)) * radSign_sq j ω
    simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, odd3, odd1, sqU,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
    rw [Finset.sum_insert hjt]
    have haj4 : (0:ℝ) ≤ (2:ℝ)^d * (a j)^4 := by positivity
    linarith

-- N6-N8 (part5)
-- N6: finite families embed isometrically into some EuclideanSpace
private theorem exists_euclidean_isometric_copy {m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin m → E) (y : Fin n → E) :
    ∃ d : ℕ, ∃ X : Fin m → EuclideanSpace ℝ (Fin d),
      ∃ Y : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i, ‖X i‖ = ‖x i‖) ∧ (∀ j, ‖Y j‖ = ‖y j‖) ∧
      (∀ i j, ⟪X i, Y j⟫_ℝ = ⟪x i, y j⟫_ℝ) := by
  have hfin : (Set.range x ∪ Set.range y).Finite :=
    (Set.finite_range x).union (Set.finite_range y)
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range x ∪ Set.range y)) :=
    FiniteDimensional.span_of_finite ℝ hfin
  let b := stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range x ∪ Set.range y))
  refine ⟨Module.finrank ℝ (Submodule.span ℝ (Set.range x ∪ Set.range y)),
    fun i => b.repr ⟨x i, Submodule.subset_span (Set.mem_union_left _ (Set.mem_range_self i))⟩,
    fun j => b.repr ⟨y j, Submodule.subset_span (Set.mem_union_right _ (Set.mem_range_self j))⟩,
    ?_, ?_, ?_⟩
  · intro i
    rw [b.repr.norm_map]
    exact (Submodule.norm_coe _).symm
  · intro j
    rw [b.repr.norm_map]
    exact (Submodule.norm_coe _).symm
  · intro i j
    rw [b.repr.inner_map_map]
    exact Submodule.coe_inner _ _ _

/-- The set of values `|∑ i, ∑ j, A i j * ⟪x i, y j⟫|`, over all dimensions `d` and all families
`x` (indexed by `Fin m`) and `y` (indexed by `Fin n`) of vectors of norm at most `1` in
`EuclideanSpace ℝ (Fin d)`. -/
private def gtSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set ℝ :=
  { r : ℝ | ∃ d : ℕ, ∃ x : Fin m → EuclideanSpace ℝ (Fin d),
    ∃ y : Fin n → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖x i‖ ≤ 1) ∧ (∀ j, ‖y j‖ ≤ 1) ∧ r = |∑ i, ∑ j, A i j * ⟪x i, y j⟫_ℝ| }

/-- Supremum of `|∑ A ⟪x, y⟫|` over Euclidean unit-ball families. -/
private noncomputable def gtBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := sSup (gtSet A)

-- N7
private theorem gtBound_mem_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (0:ℝ) ∈ gtSet A :=
  ⟨0, fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp, by simp⟩

private theorem gtBound_bdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : BddAbove (gtSet A) := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro _ ⟨d, x, y, hx, hy, rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hx i) (hy j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))

-- N8: transfer bound for arbitrary real inner product spaces
private theorem abs_sum_inner_le_gtBound_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {s t : ℝ} (a : Fin m → E) (b : Fin n → E) (ha : ∀ i, ‖a i‖ ≤ s) (hb : ∀ j, ‖b j‖ ≤ t) :
    |∑ i, ∑ j, A i j * ⟪a i, b j⟫_ℝ| ≤ gtBound A * s * t := by
  -- If `m = 0` or `n = 0` then `gtBound A = 0`; otherwise `0 ≤ ‖a i‖ ≤ s` and `0 ≤ ‖b j‖ ≤ t`.
  have hzero (h : IsEmpty (Fin m) ∨ IsEmpty (Fin n)) : gtBound A = 0 := by
    refine le_antisymm (csSup_le ⟨0, gtBound_mem_zero A⟩ ?_)
      (le_csSup (gtBound_bdd A) (gtBound_mem_zero A))
    rintro _ ⟨d, x, y, -, -, rfl⟩
    rcases h with h | h <;> simp
  rcases isEmpty_or_nonempty (Fin m) with h | ⟨⟨i₀⟩⟩
  · simp [hzero (.inl h)]
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨j₀⟩⟩
  · simp [hzero (.inr h)]
  have hs : 0 ≤ s := (norm_nonneg _).trans (ha i₀)
  have ht : 0 ≤ t := (norm_nonneg _).trans (hb j₀)
  -- Scaling a vector of norm at most `r` by `r⁻¹` and then by `r` gives it back, even if `r = 0`.
  have hscale {r : ℝ} {v : E} (hv : ‖v‖ ≤ r) : r • r⁻¹ • v = v := by
    rcases eq_or_ne r 0 with rfl | hr
    · rw [norm_le_zero_iff.1 hv, smul_zero, smul_zero]
    · exact smul_inv_smul₀ hr v
  obtain ⟨d, X, Y, hXn, hYn, hXY⟩ :=
    exists_euclidean_isometric_copy (fun i => s⁻¹ • a i) (fun j => t⁻¹ • b j)
  have hle : |∑ i, ∑ j, A i j * ⟪X i, Y j⟫_ℝ| ≤ gtBound A :=
    le_csSup (gtBound_bdd A) ⟨d, X, Y, fun i => by
      rw [hXn i, norm_smul_of_nonneg (inv_nonneg.2 hs)]
      exact inv_mul_le_one_of_le₀ (ha i) hs, fun j => by
      rw [hYn j, norm_smul_of_nonneg (inv_nonneg.2 ht)]
      exact inv_mul_le_one_of_le₀ (hb j) ht, rfl⟩
  have esum : (∑ i, ∑ j, A i j * ⟪a i, b j⟫_ℝ)
      = (s * t) * (∑ i, ∑ j, A i j * ⟪X i, Y j⟫_ℝ) := by
    simp only [Finset.mul_sum, hXY]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← hscale (ha i), ← hscale (hb j), real_inner_smul_left, real_inner_smul_right]
    ring
  rw [esum, abs_mul, abs_of_nonneg (mul_nonneg hs ht)]
  exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hs ht)).trans_eq (by ring)

-- N9-N10 (part6)
-- N9a
private theorem radEmbed_moment_a {d : ℕ} (X Y : EuclideanSpace ℝ (Fin d)) :
    ∑ ω : Fin d → Bool, radEmbed X ω * radEmbed Y ω = (2:ℝ)^d * ⟪X, Y⟫_ℝ := by
  refine (radSign_second_moment Finset.univ (fun k => X k) (fun k => Y k)).trans ?_
  simp [PiLp.inner_apply, mul_comm]

-- N9b
private theorem radEmbed_moment_b {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    ∑ ω : Fin d → Bool, (radEmbed X ω)^2 = (2:ℝ)^d * ‖X‖^2 := by
  simpa only [sq, real_inner_self_eq_norm_mul_norm] using radEmbed_moment_a X X

-- N9c
private theorem radEmbed_moment_c {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    ∑ ω : Fin d → Bool, (radEmbed X ω)^4 ≤ 3 * (2:ℝ)^d * ‖X‖^4 := by
  refine (radSign_fourth_moment_le Finset.univ (fun k => X k)).trans_eq ?_
  rw [← EuclideanSpace.real_norm_sq_eq]
  ring

/-- Scale for the uniform measure on the cube. -/
private noncomputable def cubeScale (d : ℕ) : ℝ := Real.sqrt (((2:ℝ)^d)⁻¹)

private theorem cubeScale_sq (d : ℕ) : cubeScale d * cubeScale d = ((2:ℝ)^d)⁻¹ :=
  Real.mul_self_sqrt (by positivity)

/-- Embed a function on the cube as a Euclidean vector with uniform-measure scaling. -/
private noncomputable def scaledVec {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    EuclideanSpace ℝ (Fin d → Bool) :=
  WithLp.toLp 2 (fun ω => cubeScale d * f ω)

-- N10i
private theorem scaledVec_inner {d : ℕ} (f g : (Fin d → Bool) → ℝ) :
    ⟪scaledVec f, scaledVec g⟫_ℝ = ((2:ℝ)^d)⁻¹ * ∑ ω, f ω * g ω := by
  have e : ⟪scaledVec f, scaledVec g⟫_ℝ
      = ∑ ω, (cubeScale d * f ω) * (cubeScale d * g ω) := by
    simp [scaledVec, PiLp.inner_apply, mul_comm]
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [← cubeScale_sq]; ring

-- N10ii
private theorem scaledVec_norm_sq {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    ‖scaledVec f‖^2 = ((2:ℝ)^d)⁻¹ * ∑ ω, f ω ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, scaledVec_inner]
  simp only [sq]

-- N10iii
private theorem scaledVec_add {d : ℕ} (f g : (Fin d → Bool) → ℝ) :
    scaledVec (fun ω => f ω + g ω) = scaledVec f + scaledVec g := by
  unfold scaledVec
  ext ω
  simp [mul_add]

-- N10iv
private theorem scaledVec_norm_le {d : ℕ} (f : (Fin d → Bool) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ((2 : ℝ) ^ d)⁻¹ * ∑ ω, f ω ^ 2 ≤ ρ ^ 2) :
    ‖scaledVec f‖ ≤ ρ := by
  rw [← sq_le_sq₀ (norm_nonneg _) hρ, scaledVec_norm_sq]
  exact h

-- N11 (part6)
private noncomputable def fullV {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d → Bool) := scaledVec (radEmbed X)

private noncomputable def lowV {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d → Bool) :=
  scaledVec (fun ω => truncAt 8 (radEmbed X ω))

private noncomputable def highV {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d → Bool) :=
  scaledVec (fun ω => radEmbed X ω - truncAt 8 (radEmbed X ω))

-- N11a
private theorem fullV_eq {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    fullV X = lowV X + highV X := by
  change scaledVec (radEmbed X) = scaledVec _ + scaledVec _
  rw [← scaledVec_add]
  simp only [add_sub_cancel]

-- N11b
private theorem fullV_inner {d : ℕ} (X Y : EuclideanSpace ℝ (Fin d)) :
    ⟪fullV X, fullV Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  change ⟪scaledVec (radEmbed X), scaledVec (radEmbed Y)⟫_ℝ = _
  rw [scaledVec_inner, radEmbed_moment_a, inv_mul_cancel_left₀ (by positivity : (2:ℝ)^d ≠ 0)]

-- N11c
private theorem fullV_norm_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (hX : ‖X‖ ≤ 1) :
    ‖fullV X‖ ≤ 1 := by
  change ‖scaledVec (radEmbed X)‖ ≤ 1
  apply scaledVec_norm_le _ (by norm_num)
  rw [radEmbed_moment_b, inv_mul_cancel_left₀ (by positivity : (2:ℝ)^d ≠ 0), one_pow]
  exact pow_le_one₀ (norm_nonneg X) hX

-- N11d
private theorem lowV_norm_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (hX : ‖X‖ ≤ 1) :
    ‖lowV X‖ ≤ 1 := by
  change ‖scaledVec (fun ω => truncAt 8 (radEmbed X ω))‖ ≤ 1
  apply scaledVec_norm_le _ (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ =>
    (truncAt_facts (by norm_num)).2.1) (by positivity)) ?_
  rw [← scaledVec_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (fullV_norm_le X hX) 2

-- N11e
private theorem highV_norm_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (hX : ‖X‖ ≤ 1) :
    ‖highV X‖ ≤ 1/4 := by
  change ‖scaledVec (fun ω => radEmbed X ω - truncAt 8 (radEmbed X ω))‖ ≤ 1/4
  apply scaledVec_norm_le _ (by norm_num)
  rw [inv_mul_le_iff₀ (by positivity)]
  have hsum : (∑ ω, (radEmbed X ω - truncAt 8 (radEmbed X ω))^2) * 8^2 ≤
      ∑ ω, (radEmbed X ω)^4 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ω _ => (truncAt_facts (by norm_num)).2.2
  have h1 : (2:ℝ)^d * ‖X‖^4 ≤ (2:ℝ)^d :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg X) hX)
  linarith [radEmbed_moment_c X, (by positivity : (0:ℝ) < (2:ℝ)^d)]

-- N12-N15 (part7)
-- N12: low part bounded by sign maximum
private theorem low_part_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {β : ℝ}
    (hsign : ∀ (ε : Fin m → ℝ) (δ : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) → (∀ j, δ j = 1 ∨ δ j = -1) →
      |∑ i : Fin m, ∑ j : Fin n, A i j * ε i * δ j| ≤ β)
    {d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    |∑ i, ∑ j, A i j * ⟪lowV (X i), lowV (Y j)⟫_ℝ| ≤ 64 * β := by
  have einner : ∀ i j, ⟪lowV (X i), lowV (Y j)⟫_ℝ
      = ((2:ℝ)^d)⁻¹ * ∑ ω, truncAt 8 (radEmbed (X i) ω) * truncAt 8 (radEmbed (Y j) ω) :=
    fun _ _ => scaledVec_inner _ _
  have esum : (∑ i, ∑ j, A i j * ⟪lowV (X i), lowV (Y j)⟫_ℝ)
      = ((2:ℝ)^d)⁻¹ * ∑ ω : Fin d → Bool, (∑ i, ∑ j,
        A i j * truncAt 8 (radEmbed (X i) ω) * truncAt 8 (radEmbed (Y j) ω)) := by
    simp only [einner, Finset.mul_sum]
    refine ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hF : ∀ ω : Fin d → Bool,
      |∑ i, ∑ j, A i j * truncAt 8 (radEmbed (X i) ω) * truncAt 8 (radEmbed (Y j) ω)|
        ≤ 64 * β := fun ω =>
    (abs_bilinear_le_sq_mul_of_sign_bound A hsign _ _ (fun i => (truncAt_facts (by norm_num)).1)
      (fun j => (truncAt_facts (by norm_num)).1)).trans_eq (by norm_num)
  rw [esum, abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ω _ => hF ω).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]

-- N13
private theorem euclidean_self_improving_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {β : ℝ}
    (hsign : ∀ (ε : Fin m → ℝ) (δ : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) → (∀ j, δ j = 1 ∨ δ j = -1) →
      |∑ i : Fin m, ∑ j : Fin n, A i j * ε i * δ j| ≤ β)
    {d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ i, ‖X i‖ ≤ 1) (hY : ∀ j, ‖Y j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪X i, Y j⟫_ℝ| ≤ 64 * β + gtBound A / 2 := by
  have hsplit : (∑ i, ∑ j, A i j * ⟪X i, Y j⟫_ℝ)
      = (∑ i, ∑ j, A i j * ⟪lowV (X i), lowV (Y j)⟫_ℝ)
        + (∑ i, ∑ j, A i j * ⟪highV (X i), fullV (Y j)⟫_ℝ)
        + (∑ i, ∑ j, A i j * ⟪lowV (X i), highV (Y j)⟫_ℝ) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← fullV_inner, fullV_eq (X i), fullV_eq (Y j), inner_add_left, inner_add_right,
      ← fullV_eq (Y j)]
    ring
  have hS2 := abs_sum_inner_le_gtBound_mul A _ _
    (fun i => highV_norm_le _ (hX i)) (fun j => fullV_norm_le _ (hY j))
  have hS3 := abs_sum_inner_le_gtBound_mul A _ _
    (fun i => lowV_norm_le _ (hX i)) (fun j => highV_norm_le _ (hY j))
  rw [hsplit]
  linarith [abs_add_three (∑ i, ∑ j, A i j * ⟪lowV (X i), lowV (Y j)⟫_ℝ)
    (∑ i, ∑ j, A i j * ⟪highV (X i), fullV (Y j)⟫_ℝ)
    (∑ i, ∑ j, A i j * ⟪lowV (X i), highV (Y j)⟫_ℝ), low_part_bound A hsign X Y]

-- N14
private theorem gtBound_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {β : ℝ}
    (hsign : ∀ (ε : Fin m → ℝ) (δ : Fin n → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) → (∀ j, δ j = 1 ∨ δ j = -1) →
      |∑ i : Fin m, ∑ j : Fin n, A i j * ε i * δ j| ≤ β) :
    gtBound A ≤ 128 * β := by
  have hstep : gtBound A ≤ 64 * β + gtBound A / 2 := by
    refine csSup_le ⟨0, gtBound_mem_zero A⟩ ?_
    rintro _ ⟨d, x, y, hx, hy, rfl⟩
    exact euclidean_self_improving_bound A hsign x y hx hy
  linarith

-- N15: the Wanted statement, K = 128
/--
**Grothendieck's inequality (real case).** There is a constant $K > 0$ such that for all
$m, n \in \mathbb{N}$, every real $m \times n$ matrix $A = (a_{ij})$, every real inner product
space $H$ and all vectors $x_1, \dots, x_m, y_1, \dots, y_n \in H$ of norm at most $1$, there are
signs $\varepsilon_1, \dots, \varepsilon_m, \delta_1, \dots, \delta_n \in \{1, -1\}$ such that
$\bigl|\sum_{i=1}^{m} \sum_{j=1}^{n} a_{ij} \langle x_i, y_j \rangle\bigr| \le
K \bigl|\sum_{i=1}^{m} \sum_{j=1}^{n} a_{ij} \varepsilon_i \delta_j\bigr|$.
Completeness of $H$ is not needed; the classical statement for real Hilbert spaces is the special
case of a complete $H$.

Proves `Wanted` entry `grothendieck_inequality_real`.

Source: A. Grothendieck, Resume de la theorie
metrique des produits tensoriels topologiques, Bol. Soc. Mat. Sao Paulo 8 (1953) 1-79, inequality;
Pisier, Grothendieck's theorem past and present, 2012; Lean states real finite-matrix scalarized
form with `Fin`-indexed unit vectors and `±1` signs, existential universal constant `K`.
-/
theorem grothendieck_inequality_real :
    ∃ K : ℝ, 0 < K ∧
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
        (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (x : Fin m → H) (y : Fin n → H),
        (∀ i, ‖x i‖ ≤ 1) → (∀ j, ‖y j‖ ≤ 1) →
        ∃ (ε : Fin m → ℝ) (δ : Fin n → ℝ),
          (∀ i, ε i = 1 ∨ ε i = -1) ∧
          (∀ j, δ j = 1 ∨ δ j = -1) ∧
          |∑ i : Fin m, ∑ j : Fin n, A i j * ⟪x i, y j⟫_ℝ| ≤
            K * |∑ i : Fin m, ∑ j : Fin n, A i j * ε i * δ j| := by
  refine ⟨128, by norm_num, fun m n A H _ _ x y hx hy => ?_⟩
  let σ : Bool → ℝ := fun b => if b then 1 else -1
  have hσ1 : ∀ b, σ b = 1 ∨ σ b = -1 := by simp [σ]
  have hσ : ∀ r : ℝ, (r = 1 ∨ r = -1) → σ (decide (r = 1)) = r := by
    rintro r (rfl | rfl) <;> norm_num [σ]
  obtain ⟨⟨ps, qs⟩, hmax⟩ := Finite.exists_max
    (fun pq : (Fin m → Bool) × (Fin n → Bool) => |∑ i, ∑ j, A i j * σ (pq.1 i) * σ (pq.2 j)|)
  refine ⟨fun i => σ (ps i), fun j => σ (qs j), fun i => hσ1 _, fun j => hσ1 _, ?_⟩
  have hN8 := abs_sum_inner_le_gtBound_mul A x y hx hy
  rw [mul_one, mul_one] at hN8
  refine hN8.trans (gtBound_le A fun ε' δ' hε' hδ' => ?_)
  have h := hmax ⟨fun i => decide (ε' i = 1), fun j => decide (δ' j = 1)⟩
  simpa only [hσ _ (hε' _), hσ _ (hδ' _)] using h

end MathlibExt.Analysis.FunctionalAnalysis.GrothendieckInequalityWanted
end
