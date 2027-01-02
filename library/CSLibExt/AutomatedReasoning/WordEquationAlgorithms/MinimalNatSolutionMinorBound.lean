/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.ComponentwiseMinimalNatSolution
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.MinorBoundIdentityRows
import MathlibExt.LinearAlgebra.Matrix.RankManifold
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith

/-!
# Determinant bound for minimal natural solutions of mixed linear systems

Let $A$ and $C$ be integer matrices with $r$ columns, and let $M$ be a real number such that every
square submatrix of the matrix obtained by stacking $C$ below $A$ has a determinant of absolute
value at most $M$. If $q$ is a componentwise-minimal natural solution of $Ax = b$, $Cx \ge d$, then
$q_j \le (w + r) M$ for every $j$, where $w = \sum_i |b_i| + \sum_i |d_i|$
(`IsComponentwiseMinimalNatSolution.le_of_abs_det_submatrix_le`).

## Outline of the proof

The pairs $(x, \xi) \in \mathbb R^r \times \mathbb R$ with $Ax = \xi b$, $Cx \ge \xi d$, $x \ge 0$
and $\xi \ge 0$ form a polyhedral cone, and $(q, 1)$ lies in it. The constraints $x \ge 0$ are the
rows of an identity matrix stacked below $A$ and $C$. These rows keep the bound $M$ on the
determinants (`abs_det_submatrix_append_one_le`).

1. $(q, 1)$ is a sum of at most $r + 1$ extreme vectors of the cone (`exists_sum_extreme`). A
   nonzero vector of the cone is extreme if the constraints that hold with equality at it determine
   it up to a factor.
2. An extreme vector $(x, \xi)$ with $\xi > 0$ satisfies $x_j \le \xi w M$, by Cramer's rule
   (`vertex_le`).
3. An extreme vector $(x, 0)$ has a multiple $(g, 0)$ in which $g$ is a nonzero natural vector with
   entries at most $M$, again by Cramer's rule (`exists_ray`). If $(x, 0)$ is one of the summands,
   then $x \le g$, because otherwise $q - g$ would be a natural solution below $q$.
4. The coordinates $\xi$ of the summands add up to $1$. So the summands with $\xi > 0$ add at most
   $w M$ to $q_j$, and there is at least one of them. The others are at most $r$ in number, and each
   of them adds at most $M$.

## Implementation notes

Step 1 has a short direct proof here, for pointed cones. A version for all polyhedral cones is
`exists_conformal_sum_of_mem_polyhedralCone` in the namespace
`Domains.Biology.Dynamics.ConformalElementaryVectors`, but this library does not import `Domains`.

## References

* [A. Jeż, *Recompression: a simple and powerful technique for word equations*, arXiv:1203.3705v3
  (2014)][jez2014recompressionv3], §8, Claim 5, p. 34. The paper states the bound without a proof
  and attributes it to J. von zur Gathen and M. Sieveking (1978) and, independently, to
  J. L. Lambert (1987).
-/

public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.MinimalSolutions

open Matrix Module

/-! ### Sums of extreme vectors in a pointed cone

Finitely many functionals `a i` cut out the cone of the vectors `z` with `0 ≤ a i z` for every `i`.
It is *pointed* if `0` is the only `z` for which `z` and `-z` both lie in it. A functional is
*active* at `z` if it vanishes there. A nonzero vector `e` of the cone is *extreme* if the
functionals that are active at `e` vanish together only on the line of `e`.
-/

section Cone

variable {V κ : Type*} [AddCommGroup V] [Module ℝ V]

/-- The common kernel of the functionals of the family `a` that are active at `z`. -/
private def activeKer (a : κ → V →ₗ[ℝ] ℝ) (z : V) : Submodule ℝ V where
  carrier := {y | ∀ i, a i z = 0 → a i y = 0}
  zero_mem' := fun i _ => map_zero (a i)
  add_mem' := fun hx hy i hi => by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' := fun c x hx i hi => by rw [map_smul, hx i hi, smul_zero]

variable [Finite κ] {a : κ → V →ₗ[ℝ] ℝ}

/-- Let `y` lie in the common kernel of the functionals that are active at a vector `z` of the cone,
and let some functional be negative at `y`. Then one can move from `z` along `y` inside the cone
until one more functional is active. -/
private theorem exists_add_smul_mem {z y : V} (hz : ∀ i, 0 ≤ a i z) (hy : y ∈ activeKer a z)
    (hneg : ∃ i, a i y < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ a i (z + t • y)) ∧ activeKer a (z + t • y) < activeKer a z := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨i₁, hi₁⟩ := hneg
  obtain ⟨i₀, hi₀, hmin⟩ := (Finset.univ.filter fun i => a i y < 0).exists_min_image
    (fun i => a i z / -a i y) ⟨i₁, by simp [hi₁]⟩
  have hy₀ : a i₀ y < 0 := (Finset.mem_filter.1 hi₀).2
  have hz₀ : 0 < a i₀ z := lt_of_le_of_ne (hz i₀) fun h => hy₀.ne (hy i₀ h.symm)
  have ht : 0 < a i₀ z / -a i₀ y := div_pos hz₀ (neg_pos.2 hy₀)
  have hval : ∀ i, a i (z + (a i₀ z / -a i₀ y) • y) = a i z + a i₀ z / -a i₀ y * a i y :=
    fun i => by rw [map_add, map_smul, smul_eq_mul]
  have h0 : a i₀ (z + (a i₀ z / -a i₀ y) • y) = 0 := by
    have := div_mul_cancel₀ (a i₀ z) (neg_pos.2 hy₀).ne'
    rw [hval]
    linarith
  refine ⟨_, ht, fun i => ?_, ?_⟩
  · rw [hval]
    by_cases hi : a i y < 0
    · have h := (le_div_iff₀ (neg_pos.2 hi)).1 (hmin i (by simp [hi]))
      linarith
    · exact add_nonneg (hz i) (mul_nonneg ht.le (not_lt.1 hi))
  · refine IsConcreteLE.lt_iff_le_and_exists.2
      ⟨fun v hv i hi => hv i ?_, z, fun i hi => hi, fun h => hz₀.ne' (h i₀ h0)⟩
    rw [hval, hi, hy i hi, mul_zero, add_zero]

/-- For a nonzero vector `z` of a pointed cone, there is an extreme vector at which all the
functionals that are active at `z` are active. -/
private theorem exists_extreme [FiniteDimensional ℝ V]
    (ha : ∀ y, (∀ i, 0 ≤ a i y) → (∀ i, 0 ≤ a i (-y)) → y = 0) (z : V) (hz : ∀ i, 0 ≤ a i z)
    (hz0 : z ≠ 0) :
    ∃ e, (∀ i, 0 ≤ a i e) ∧ e ≠ 0 ∧ activeKer a e ≤ activeKer a z ∧
      activeKer a e ≤ Submodule.span ℝ {e} := by
  induction hn : finrank ℝ (activeKer a z) using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  by_cases hle : activeKer a z ≤ Submodule.span ℝ {z}
  · exact ⟨z, hz, hz0, le_rfl, hle⟩
  -- Off the line of `z` there is `y` in the kernel, and one of `y` and `-y` leaves the cone.
  obtain ⟨y, hy, hyz, hneg⟩ :
      ∃ y ∈ activeKer a z, y ∉ Submodule.span ℝ {z} ∧ ∃ i, a i y < 0 := by
    obtain ⟨y, hy, hyz⟩ := IsConcreteLE.not_le_iff_exists.1 hle
    by_contra! h
    exact hyz (ha y (h y hy hyz) (h (-y) (neg_mem hy) (by rwa [neg_mem_iff])) ▸ zero_mem _)
  obtain ⟨t, ht, hK, hlt⟩ := exists_add_smul_mem hz hy hneg
  have hne : z + t • y ≠ 0 := by
    intro h
    refine hyz ((Submodule.smul_mem_iff _ ht.ne').1 ?_)
    rw [eq_neg_of_add_eq_zero_right h]
    exact neg_mem (Submodule.mem_span_singleton_self z)
  obtain ⟨e, he, he0, hez, hee⟩ :=
    ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) _ hK hne rfl
  exact ⟨e, he, he0, hez.trans hlt.le, hee⟩

/-- Every vector `z` of a pointed cone is a sum of extreme vectors, at most as many as the dimension
of the common kernel of the functionals that are active at `z`. -/
private theorem exists_sum_extreme [FiniteDimensional ℝ V]
    (ha : ∀ y, (∀ i, 0 ≤ a i y) → (∀ i, 0 ≤ a i (-y)) → y = 0) (z : V) (hz : ∀ i, 0 ≤ a i z) :
    ∃ s : Multiset V, s.card ≤ finrank ℝ (activeKer a z) ∧ s.sum = z ∧
      ∀ e ∈ s, (∀ i, 0 ≤ a i e) ∧ e ≠ 0 ∧ activeKer a e ≤ Submodule.span ℝ {e} := by
  induction hn : finrank ℝ (activeKer a z) using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  by_cases hz0 : z = 0
  · exact ⟨0, by simp, by simp [hz0], by simp⟩
  obtain ⟨e, he, he0, hez, hee⟩ := exists_extreme ha z hz hz0
  have hneg : ∃ i, a i (-e) < 0 := by
    by_contra! h
    exact he0 (ha e he h)
  obtain ⟨t, ht, hK, hlt⟩ := exists_add_smul_mem hz (neg_mem (hez fun i hi => hi)) hneg
  have hrank := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨s, hcard, hsum, hs⟩ := ih _ (hn ▸ hrank) _ hK rfl
  refine ⟨t • e ::ₘ s, by rw [Multiset.card_cons]; omega,
    by rw [Multiset.sum_cons, hsum, smul_neg]; abel, fun e' he' => ?_⟩
  rcases Multiset.mem_cons.1 he' with rfl | he'
  · refine ⟨fun i => by rw [map_smul]; exact mul_nonneg ht.le (he i), smul_ne_zero ht.ne' he0, ?_⟩
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht.ne')]
    exact le_trans (fun v hv i hi => hv i (by rw [map_smul, hi, smul_zero])) hee
  · exact hs e' he'

end Cone

/-! ### Cramer's rule with bounded minors -/

section Minors

variable {s r : ℕ} {D : Matrix (Fin s) (Fin r) ℤ} {M : ℝ}

/-- Every square submatrix of `D`, with rows and columns in their order, has a determinant of
absolute value at most `M`. -/
private def MinorsLE (D : Matrix (Fin s) (Fin r) ℤ) (M : ℝ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → Fin s) (g : Fin k → Fin r), StrictMono f → StrictMono g →
    |((D.submatrix f g).det : ℝ)| ≤ M

private theorem MinorsLE.one_le (hD : MinorsLE D M) : 1 ≤ M := by
  simpa using hD 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) fun i => i.elim0

/-- The bound on the minors also holds for rows chosen in any order and with repetitions. -/
private theorem MinorsLE.abs_det_le (hD : MinorsLE D M) {k : ℕ} (f : Fin k → Fin s)
    {g : Fin k → Fin r} (hg : StrictMono g) : |((D.submatrix f g).det : ℝ)| ≤ M := by
  by_cases hf : Function.Injective f
  · have h := hD k (f ∘ Tuple.sort f) g ((Tuple.monotone_sort f).strictMono_of_injective
      (hf.comp (Tuple.sort f).injective)) hg
    have e : D.submatrix (f ∘ Tuple.sort f) g = (D.submatrix f g).submatrix (Tuple.sort f) id :=
      rfl
    rw [e, det_permute] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort f)) with hs | hs <;> rw [hs] at h <;>
      simpa using h
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf
    rw [det_zero_of_row_eq hne (funext fun l => by simp [hij]), Int.cast_zero, abs_zero]
    exact zero_le_one.trans hD.one_le

/-- `M` bounds the entries of the adjugate of a matrix of `r` rows of `D`. Up to sign, they are
determinants of order `r - 1` of rows and columns of `D`. -/
private theorem MinorsLE.abs_adjugate_le (hD : MinorsLE D M) (f : Fin r → Fin s) (j i : Fin r) :
    |((D.submatrix f id).adjugate j i : ℝ)| ≤ M := by
  cases r with
  | zero => exact j.elim0
  | succ n =>
    rw [adjugate_fin_succ_eq_det_submatrix, submatrix_submatrix, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hD.abs_det_le _ (Fin.strictMono_succAbove j)

/-- Cramer's rule, with the adjugate, for an integer matrix and real unknowns. -/
private theorem det_mul_eq (G : Matrix (Fin r) (Fin r) ℤ) {x c : Fin r → ℝ}
    (h : ∀ i, ∑ j, (G i j : ℝ) * x j = c i) (j : Fin r) :
    (G.det : ℝ) * x j = ∑ i, (G.adjugate j i : ℝ) * c i := by
  have h1 : (Int.castRingHom ℝ).mapMatrix G *ᵥ x = c := funext h
  have h2 : ((Int.castRingHom ℝ).mapMatrix G).adjugate *ᵥ c =
      ((Int.castRingHom ℝ).mapMatrix G).det • x := by
    rw [← h1, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [← RingHom.map_adjugate, ← RingHom.map_det] at h2
  exact (congrFun h2 j).symm

/-- If only `0` is orthogonal to all the rows of `D` in `T`, then `r` distinct rows in `T` form a
matrix with nonzero determinant. -/
private theorem exists_det_ne_zero (D : Matrix (Fin s) (Fin r) ℤ) (T : Set (Fin s))
    (hT : ∀ y : Fin r → ℝ, (∀ i ∈ T, ∑ j, (D i j : ℝ) * y j = 0) → y = 0) :
    ∃ f : Fin r → Fin s, Function.Injective f ∧ (∀ i, f i ∈ T) ∧
      (D.submatrix f id).det ≠ 0 := by
  classical
  have := Fintype.ofFinite T
  let E : Matrix T (Fin r) ℝ := fun i j => (D i j : ℝ)
  have hinj : Function.Injective E.mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun y hy => hT y fun i hi => congrFun hy ⟨i, hi⟩
  obtain ⟨f, c, h⟩ := E.exists_isUnit_det_submatrix_of_rank_eq (k := r)
    (by rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, finrank_fin_fun])
  refine ⟨fun i => f i, Subtype.val_injective.comp f.injective, fun i => (f i).2, fun h0 =>
    h.ne_zero ?_⟩
  -- The columns are all chosen, in some order `c`.
  have e : E.submatrix f c = ((D.submatrix (fun i => (f i : Fin s)) id).submatrix id
      (Equiv.ofBijective c (Finite.injective_iff_bijective.1 c.injective))).map
        (Int.castRingHom ℝ) := rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_permute', h0, mul_zero, map_zero]

end Minors

/-! ### The homogenized system -/

section System

variable {s r : ℕ} {ι : Type*} {D : Matrix (Fin s) (Fin r) ℤ} {β : Fin s → ℤ} {u : ι → Fin s}
  {ρ : Fin r → Fin s} {M : ℝ}

/-- The constraint `D i x ≥ β i`, homogenized: the value at `(x, ξ)` is `D i x - ξ β i`. -/
private def rowFun (D : Matrix (Fin s) (Fin r) ℤ) (β : Fin s → ℤ) (i : Fin s) :
    (Fin r → ℝ) × ℝ →ₗ[ℝ] ℝ :=
  LinearMap.proj i ∘ₗ (D.map (Int.cast : ℤ → ℝ)).mulVecLin ∘ₗ LinearMap.fst ℝ (Fin r → ℝ) ℝ -
    (β i : ℝ) • LinearMap.snd ℝ (Fin r → ℝ) ℝ

private theorem rowFun_apply (i : Fin s) (v : (Fin r → ℝ) × ℝ) :
    rowFun D β i v = ∑ j, (D i j : ℝ) * v.1 j - β i * v.2 := rfl

/-- The functionals that cut out the cone of the homogenized system `D x ≥ β`, with equality in the
rows `u i`, together with `ξ ≥ 0`. -/
private def coneFun (D : Matrix (Fin s) (Fin r) ℤ) (β : Fin s → ℤ) (u : ι → Fin s) :
    Fin s ⊕ ι ⊕ Unit → (Fin r → ℝ) × ℝ →ₗ[ℝ] ℝ :=
  Sum.elim (rowFun D β) (Sum.elim (fun i => -rowFun D β (u i)) fun _ => LinearMap.snd ℝ _ _)

/-- An integer vector `y` solves the system if and only if `(y, 1)` lies in the cone. -/
private theorem coneFun_nonneg_iff (y : Fin r → ℤ) :
    (∀ i, 0 ≤ coneFun D β u i (fun j => (y j : ℝ), 1)) ↔
      (∀ i, β i ≤ (D *ᵥ y) i) ∧ ∀ i, (D *ᵥ y) (u i) = β (u i) := by
  have h : ∀ i, rowFun D β i (fun j => (y j : ℝ), 1) = (((D *ᵥ y) i - β i : ℤ) : ℝ) := fun i => by
    simp [rowFun_apply, mulVec, dotProduct]
  simp only [Sum.forall, coneFun, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, h,
    LinearMap.snd_apply, ← Int.cast_neg, Int.cast_nonneg_iff]
  refine ⟨fun ⟨h1, h2, _⟩ => ⟨fun i => ?_, fun i => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨fun i => ?_, fun i => ?_, fun _ => zero_le_one⟩⟩
  · linarith [h1 i]
  · linarith [h1 (u i), h2 i]
  · linarith [h1 i]
  · linarith [h2 i]

/-- If `y` is orthogonal to all the rows of `D` that are active at an extreme vector `e`, then
`(y, 0)` is a multiple of `e`. -/
private theorem exists_smul_eq {e : (Fin r → ℝ) × ℝ}
    (hee : activeKer (coneFun D β u) e ≤ Submodule.span ℝ {e}) {y : Fin r → ℝ}
    (hy : ∀ i, rowFun D β i e = 0 → ∑ j, (D i j : ℝ) * y j = 0) : ∃ c : ℝ, c • e = (y, 0) := by
  have h : ∀ i, rowFun D β i e = 0 → rowFun D β i (y, 0) = 0 := fun i hi => by
    rw [rowFun_apply, hy i hi, mul_zero, sub_zero]
  refine Submodule.mem_span_singleton.1 (hee ?_)
  rintro (i | i | i) hi
  · exact h i hi
  · exact neg_eq_zero.2 (h (u i) (neg_eq_zero.1 hi))
  · rfl

/-- **Vertices.** An extreme vector `(x, ξ)` with `ξ > 0` satisfies `x j ≤ ξ (∑ i, |β i|) M`. -/
private theorem vertex_le (hD : MinorsLE D M) {e : (Fin r → ℝ) × ℝ}
    (hee : activeKer (coneFun D β u) e ≤ Submodule.span ℝ {e}) (h2 : 0 < e.2) (j : Fin r) :
    e.1 j ≤ e.2 * ((∑ i, |(β i : ℝ)|) * M) := by
  obtain ⟨f, hinj, hf, hdet⟩ := exists_det_ne_zero D {i | rowFun D β i e = 0} fun y hy => by
    obtain ⟨c, hc⟩ := exists_smul_eq hee hy
    have hc0 : c = 0 := (mul_eq_zero.1 (congrArg Prod.snd hc)).resolve_right h2.ne'
    rw [hc0, zero_smul] at hc
    exact (congrArg Prod.fst hc).symm
  have h1 : (1 : ℝ) ≤ |((D.submatrix f id).det : ℝ)| := by exact_mod_cast Int.one_le_abs hdet
  calc e.1 j ≤ |e.1 j| := le_abs_self _
    _ ≤ |((D.submatrix f id).det : ℝ)| * |e.1 j| := le_mul_of_one_le_left (abs_nonneg _) h1
    _ = |∑ i, ((D.submatrix f id).adjugate j i : ℝ) * (β (f i) * e.2)| := by
        rw [← abs_mul, det_mul_eq (D.submatrix f id) (x := e.1) (c := fun i => β (f i) * e.2)
          fun i => sub_eq_zero.1 (hf i)]
    _ ≤ ∑ i, |((D.submatrix f id).adjugate j i : ℝ) * (β (f i) * e.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, M * (|(β (f i) : ℝ)| * e.2) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_mul, abs_of_pos h2]
        exact mul_le_mul_of_nonneg_right (hD.abs_adjugate_le f j i)
          (mul_nonneg (abs_nonneg _) h2.le)
    _ = e.2 * ((∑ i, |(β (f i) : ℝ)|) * M) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ e.2 * ((∑ i, |(β i : ℝ)|) * M) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
          (zero_le_one.trans hD.one_le)) h2.le
        exact (Finset.sum_map Finset.univ ⟨f, hinj⟩ fun i => |(β i : ℝ)|).symm.trans_le
          (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)

/-- **Rays.** If the system contains the constraints `x ≥ 0` as the rows `ρ i`, then an extreme
vector `(x, 0)` has a multiple `(g, 0)` in which `g` is a nonzero natural vector with entries at
most `M`. -/
private theorem exists_ray (hD : MinorsLE D M) (hρ : ∀ i v, rowFun D β (ρ i) v = v.1 i)
    {e : (Fin r → ℝ) × ℝ} (hee : activeKer (coneFun D β u) e ≤ Submodule.span ℝ {e})
    (he0 : e ≠ 0) (h1 : ∀ j, 0 ≤ e.1 j) (h2 : e.2 = 0) :
    ∃ (g : Fin r → ℤ) (t : ℝ), t • e = (fun j => (g j : ℝ), 0) ∧ 0 ≤ g ∧ g ≠ 0 ∧
      ∀ j, (g j : ℝ) ≤ M := by
  obtain ⟨k, hk⟩ : ∃ k, e.1 k ≠ 0 := by
    by_contra! h
    exact he0 (Prod.ext (funext h) h2)
  have hk0 : 0 < e.1 k := (h1 k).lt_of_ne' hk
  have hrow : ∀ i (y : Fin r → ℝ), rowFun D β i (y, 0) = ∑ j, (D i j : ℝ) * y j := fun i y => by
    rw [rowFun_apply, mul_zero, sub_zero]
  have he : e = (e.1, 0) := Prod.ext rfl h2
  -- Only `0` is orthogonal to the active rows and to the row of the constraint `x k ≥ 0`.
  obtain ⟨f, hinj, hf, hdet⟩ := exists_det_ne_zero D (insert (ρ k) {i | rowFun D β i e = 0})
    fun y hy => by
      obtain ⟨c, hc⟩ := exists_smul_eq hee fun i hi => hy i (Set.mem_insert_of_mem _ hi)
      have hyk : y k = 0 :=
        (hρ k (y, 0)).symm.trans ((hrow _ y).trans (hy _ (Set.mem_insert _ _)))
      have hc0 : c = 0 :=
        (mul_eq_zero.1 ((congrFun (congrArg Prod.fst hc) k).trans hyk)).resolve_right hk
      rw [hc0, zero_smul] at hc
      exact (congrArg Prod.fst hc).symm
  have hdet' : ((D.submatrix f id).det : ℝ) ≠ 0 := by exact_mod_cast hdet
  have htight : ∀ i, f i ≠ ρ k → ∑ j, (D (f i) j : ℝ) * e.1 j = 0 := fun i hi => by
    rw [← hrow, ← he]
    exact (hf i).resolve_left hi
  -- The row of `x k ≥ 0` is chosen, since all the chosen rows cannot be active.
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i = ρ k := by
    by_contra! h
    have := det_mul_eq (D.submatrix f id) (c := 0) (fun i => htight i (h i)) k
    simp [hdet', hk] at this
  have hsys : ∀ j, |((D.submatrix f id).det : ℝ)| * e.1 j =
      |((D.submatrix f id).adjugate j i₀ : ℝ)| * e.1 k := by
    intro j
    rw [← abs_of_nonneg (h1 j), ← abs_mul, ← abs_of_pos hk0, ← abs_mul,
      det_mul_eq (D.submatrix f id) (c := Pi.single i₀ (e.1 k)) fun i => ?_]
    · simp [Pi.single_apply]
    · by_cases hi : i = i₀
      · subst hi
        rw [Pi.single_eq_same, ← hρ k e, he, hrow, ← hi₀]
        rfl
      · rw [Pi.single_eq_of_ne hi]
        exact htight i fun h => hi (hinj (h.trans hi₀.symm))
  refine ⟨fun j => |(D.submatrix f id).adjugate j i₀|, |((D.submatrix f id).det : ℝ)| / e.1 k,
    Prod.ext (funext fun j => ?_) (by simp [h2]), fun j => abs_nonneg _, fun h => ?_, fun j => ?_⟩
  · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, hsys, mul_div_cancel_right₀ _ hk, Int.cast_abs]
  · have h3 : (D.submatrix f id).adjugate k i₀ = 0 := abs_eq_zero.1 (congrFun h k)
    have h4 := hsys k
    rw [h3, Int.cast_zero, abs_zero, zero_mul] at h4
    exact (mul_ne_zero (abs_ne_zero.2 hdet') hk) h4
  · rw [Int.cast_abs]
    exact hD.abs_adjugate_le f j i₀

/-- The bound for a minimal integer solution `q` of a system `D x ≥ β`, with equality in the rows
`u i`, that contains the constraints `x ≥ 0` as the rows `ρ i`. -/
private theorem le_of_minimal [Finite ι] (hD : MinorsLE D M)
    (hρ : ∀ i v, rowFun D β (ρ i) v = v.1 i) {q : Fin r → ℤ}
    (hq : Minimal (fun y : Fin r → ℤ =>
      (∀ i, β i ≤ (D *ᵥ y) i) ∧ ∀ i, (D *ᵥ y) (u i) = β (u i)) q) (j : Fin r) :
    (q j : ℝ) ≤ (∑ i, |(β i : ℝ)| + r) * M := by
  have hM : 0 ≤ M := zero_le_one.trans hD.one_le
  have hfst : ∀ v, (∀ i, 0 ≤ coneFun D β u i v) → ∀ j, 0 ≤ v.1 j := fun v hv j =>
    hρ j v ▸ hv (Sum.inl (ρ j))
  have hsnd : ∀ v, (∀ i, 0 ≤ coneFun D β u i v) → 0 ≤ v.2 := fun v hv => hv (Sum.inr (Sum.inr ()))
  obtain ⟨s, hcard, hsum, hs⟩ := exists_sum_extreme (a := coneFun D β u)
    (fun y h h' => Prod.ext
      (funext fun j => le_antisymm (neg_nonneg.1 (hfst _ h' j)) (hfst _ h j))
      (le_antisymm (neg_nonneg.1 (hsnd _ h')) (hsnd _ h)))
    (fun j => (q j : ℝ), 1) ((coneFun_nonneg_iff q).2 hq.prop)
  -- By minimality, a summand `(x, 0)` is less than its natural multiple `(g, 0)`.
  have hray : ∀ e ∈ s, e.2 = 0 → e.1 j ≤ M := by
    intro e he h2
    obtain ⟨h0, he0, hee⟩ := hs e he
    obtain ⟨g, t, hg, hg0, hgne, hgM⟩ := exists_ray hD hρ hee he0 (hfst e h0) h2
    have ht : 1 < t := by
      by_contra! ht
      obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem he
      have hy : ∀ i, 0 ≤ coneFun D β u i (fun j => ((q - g) j : ℝ), 1) := by
        intro i
        have h : ((fun j => ((q - g) j : ℝ), 1) : (Fin r → ℝ) × ℝ) = (1 - t) • e + s'.sum := by
          rw [sub_smul, one_smul, hg, sub_add_eq_add_sub, ← Multiset.sum_cons, hsum]
          ext <;> simp
        rw [h, map_add, map_smul, map_multiset_sum]
        refine add_nonneg (mul_nonneg (sub_nonneg.2 ht) (h0 i)) (Multiset.sum_nonneg fun x hx => ?_)
        obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 hx
        exact (hs e' (Multiset.mem_cons_of_mem he')).1 i
      have hle : q ≤ q - g := hq.le_of_le ((coneFun_nonneg_iff _).1 hy) (sub_le_self _ hg0)
      exact hgne (le_antisymm (by simpa using hle) hg0)
    calc e.1 j ≤ t * e.1 j := le_mul_of_one_le_left (hfst e h0 j) ht.le
      _ = g j := congrFun (congrArg Prod.fst hg) j
      _ ≤ M := hgM j
  -- The coordinates `ξ` add up to `1`, so some summand is a vertex.
  obtain ⟨e₀, he₀, h₀⟩ : ∃ e ∈ s, 0 < e.2 := by
    by_contra! h
    have h1 : (s.map (LinearMap.snd ℝ (Fin r → ℝ) ℝ)).sum = 1 := by
      rw [← map_multiset_sum, hsum]
      rfl
    have h2 := Multiset.sum_le_card_nsmul (s.map (LinearMap.snd ℝ (Fin r → ℝ) ℝ)) 0 fun x hx => by
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hx
      exact h e he
    rw [h1, smul_zero] at h2
    exact zero_lt_one.not_ge h2
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem he₀
  let φ : (Fin r → ℝ) × ℝ →ₗ[ℝ] ℝ :=
    rowFun D β (ρ j) - ((∑ i, |(β i : ℝ)|) * M) • LinearMap.snd ℝ (Fin r → ℝ) ℝ
  have hφ : ∀ v, φ v = v.1 j - v.2 * ((∑ i, |(β i : ℝ)|) * M) := fun v => by
    simp [φ, hρ, mul_comm]
  have h1 : φ e₀ + (s'.map φ).sum = q j - (∑ i, |(β i : ℝ)|) * M := by
    rw [← map_multiset_sum, ← map_add, ← Multiset.sum_cons, hsum, hφ, one_mul]
  have h2 : ∀ e ∈ e₀ ::ₘ s', 0 < e.2 → φ e ≤ 0 := fun e he h => by
    rw [hφ]
    exact sub_nonpos.2 (vertex_le hD (hs e he).2.2 h j)
  have h3 : (s'.map φ).sum ≤ s'.card • M := by
    refine (Multiset.sum_le_card_nsmul _ _ fun x hx => ?_).trans_eq (by rw [Multiset.card_map])
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hx
    have he' : e ∈ e₀ ::ₘ s' := Multiset.mem_cons_of_mem he
    rcases (hsnd e (hs e he').1).eq_or_lt with h | h
    · rw [hφ, ← h, zero_mul, sub_zero]
      exact hray e he' h.symm
    · exact (h2 e he' h).trans hM
  have h4 : (s'.card : ℝ) ≤ r := by
    have := hcard.trans (Submodule.finrank_le _)
    rw [Multiset.card_cons, finrank_prod, finrank_fin_fun, finrank_self] at this
    exact_mod_cast Nat.le_of_succ_le_succ this
  rw [nsmul_eq_mul] at h3
  linarith [h2 e₀ he₀ h₀, mul_le_mul_of_nonneg_right h4 hM]

end System

/-- **Determinant bound for minimal natural solutions of mixed linear systems.** Let $r \ge 1$ and
$m, p \ge 0$ be integers, let $A$ be an integer $m \times r$ matrix, $C$ an integer $p \times r$
matrix, $b \in \mathbb Z^m$ and $d \in \mathbb Z^p$. Let $M$ be a real number such that
$|\det N| \le M$ for every square submatrix $N$ of the $(m + p) \times r$ matrix
`Matrix.of (Fin.append A C)` obtained by stacking $C$ below $A$. A square submatrix is given by
strictly increasing selections `f : Fin k → Fin (m + p)` of rows and `g : Fin k → Fin r` of columns;
the empty selection, $k = 0$, is included and has determinant $1$. Set
$w = \sum_{i=1}^m |b_i| + \sum_{i=1}^p |d_i|$, where empty sums are $0$. If
$q \in \mathbb Z_{\ge 0}^r$ is a componentwise-minimal natural solution of $Ax = b$, $Cx \ge d$
(`IsComponentwiseMinimalNatSolution`), then $q_j \le (w + r) M$ for every $j \in \{1, \dots, r\}$.

The hypothesis $r \ge 1$ is not used, because there is no coordinate $j$ when $r = 0$.

Source: [A. Jeż, *Recompression: a simple and powerful technique for word equations* (§8, Claim 5,
p. 34)][jez2014recompressionv3], which states the bound without a proof and attributes it to
J. von zur Gathen and M. Sieveking (1978) and, independently, to J. L. Lambert (1987). -/
theorem IsComponentwiseMinimalNatSolution.le_of_abs_det_submatrix_le {m p r : ℕ} (_hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin r) ℤ} {C : Matrix (Fin p) (Fin r) ℤ} {b : Fin m → ℤ} {d : Fin p → ℤ}
    {M : ℝ}
    (hM : ∀ (k : ℕ) (f : Fin k → Fin (m + p)) (g : Fin k → Fin r), StrictMono f → StrictMono g →
      |(((Matrix.of (Fin.append A C)).submatrix f g).det : ℝ)| ≤ M)
    {q : Fin r → ℤ} (hq : IsComponentwiseMinimalNatSolution A C b d q) (j : Fin r) :
    (q j : ℝ) ≤ (∑ i, |(b i : ℝ)| + ∑ i, |(d i : ℝ)| + r) * M := by
  -- The system `D x ≥ β`: the rows of `A` and `C`, then an identity block for `x ≥ 0`.
  let D : Matrix (Fin (m + p + r)) (Fin r) ℤ :=
    Matrix.of (Fin.append (Matrix.of (Fin.append A C)) (1 : Matrix (Fin r) (Fin r) ℤ))
  let β : Fin (m + p + r) → ℤ := Fin.append (Fin.append b d) 0
  have hA : ∀ i, D (Fin.castAdd r (Fin.castAdd p i)) = A i := fun i =>
    (Fin.append_left _ _ _).trans (Fin.append_left A C i)
  have hC : ∀ i, D (Fin.castAdd r (Fin.natAdd m i)) = C i := fun i =>
    (Fin.append_left _ _ _).trans (Fin.append_right A C i)
  have h1 : ∀ i, D (Fin.natAdd (m + p) i) = (1 : Matrix (Fin r) (Fin r) ℤ) i :=
    Fin.append_right _ _
  have hD : MinorsLE D M := abs_det_submatrix_append_one_le _ (MinorsLE.one_le hM) hM
  have h := le_of_minimal (D := D) (β := β) (u := fun i => Fin.castAdd r (Fin.castAdd p i))
    (ρ := Fin.natAdd (m + p)) hD (fun i v => ?_) (q := q) ?_ j
  · simpa [β, Fin.sum_univ_add] using h
  · simp [rowFun_apply, h1, β, Matrix.one_apply]
  · have hiff : ∀ y : Fin r → ℤ, ((∀ i, β i ≤ (D *ᵥ y) i) ∧
        ∀ i, (D *ᵥ y) (Fin.castAdd r (Fin.castAdd p i)) = β (Fin.castAdd r (Fin.castAdd p i))) ↔
          (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧ ∀ i, d i ≤ (C *ᵥ y) i := by
      intro y
      have hmul : ∀ i, (D *ᵥ y) i = D i ⬝ᵥ y := fun i => rfl
      have hone : ∀ i, (1 : Matrix (Fin r) (Fin r) ℤ) i ⬝ᵥ y = y i := congrFun (one_mulVec y)
      simp only [Fin.forall_fin_add, hmul, hA, hC, h1, hone, β, Fin.append_left, Fin.append_right,
        Pi.zero_apply, funext_iff]
      exact ⟨fun ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ => ⟨h3, h4, h2⟩,
        fun ⟨h3, h4, h2⟩ => ⟨⟨⟨fun i => (h4 i).ge, h2⟩, h3⟩, h4⟩⟩
    simp only [hiff]
    exact hq

end Cslib.AutomatedReasoning.MinimalSolutions
