/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import MathlibExt.GroupTheory.StableSeriesShared
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer
import MathlibExt.Algebra.Lie.BoundedEngelUniform

/-!
# Unipotent groups of bounded index in characteristic zero

This file proves `boundedUnipotentGroupFinitelyStable_holds`: a group of linear automorphisms of a
vector space over a field of characteristic zero, all of whose elements `g` satisfy
`(g - 1) ^ m = 0` for one fixed `m`, has a finite stable series. The logarithms of the group
elements span a Lie algebra of nilpotent operators; a uniform bound on the products of such
operators (from `MathlibExt.Algebra.Lie.BoundedEngelUniform`) then gives the stable series.
-/

namespace MathlibExt.GroupTheory.BoundedUnipotentGroupStableKourovka2Problem63Wanted

open MathlibExt.GroupTheory.StableSeriesShared

namespace Internal

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

section Values

variable {E : Type} [Ring E] [Algebra K E]

/- Evaluation at a scalar `t` of a polynomial with coefficients in `E`. -/
private noncomputable def evalAt (t : K) : Polynomial E →+* E :=
  Polynomial.eval₂RingHom' (RingHom.id E) (algebraMap K E t) fun a => (Algebra.commutes t a).symm

omit [CharZero K] in
private theorem evalAt_apply (t : K) (p : Polynomial E) :
    evalAt t p = ∑ i ∈ Finset.range (p.natDegree + 1), t ^ i • p.coeff i := by
  change p.eval₂ (RingHom.id E) (algebraMap K E t) = _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.id_apply, ← map_pow, Algebra.smul_def, Algebra.commutes]

omit [CharZero K] in
private theorem evalAt_C (t : K) (a : E) : evalAt t (Polynomial.C a) = a :=
  Polynomial.eval₂_C _ _

omit [CharZero K] in
private theorem evalAt_X (t : K) : evalAt t (Polynomial.X : Polynomial E) = algebraMap K E t :=
  Polynomial.eval₂_X _ _

/- A polynomial with coefficients in `E` whose values at all natural numbers lie in a subspace
`J` has all its coefficients in `J`. -/
private theorem coeff_mem_of_forall_natCast_mem (J : Submodule K E) (p : Polynomial E)
    (h : ∀ t : ℕ, evalAt (t : K) p ∈ J) (i : ℕ) : p.coeff i ∈ J := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_
  let ψ : E →ₗ[K] K := φ ∘ₗ J.mkQ
  let q : Polynomial K := ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (ψ (p.coeff j)) * Polynomial.X ^ j
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K)) fun t => ?_
    have h2 : ψ (evalAt (t : K) p) = 0 := by simp [ψ, (Submodule.Quotient.mk_eq_zero J).mpr (h t)]
    rw [evalAt_apply] at h2
    simp only [map_sum, map_smul, smul_eq_mul] at h2
    simpa [q, Polynomial.eval_finsetSum, mul_comm (ψ _)] using h2
  have hc := congrArg (fun r => r.coeff i) hq
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range] at hc
  split_ifs at hc with hi
  · exact hc
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]

private theorem eq_of_forall_natCast {p q : Polynomial E}
    (h : ∀ t : ℕ, evalAt (t : K) p = evalAt (t : K) q) : p = q := by
  rw [← sub_eq_zero]
  ext i
  simpa using coeff_mem_of_forall_natCast_mem (⊥ : Submodule K E) (p - q)
    (fun t => by simp [h t]) i

-- In characteristic zero the binomial expansion stops at `j < m` when `(u - 1) ^ m = 0`.
variable (K) in
private theorem exists_powers {m : ℕ} {u : E} (hu : (u - 1) ^ m = 0) :
    ∃ p : Polynomial E, ∀ t : ℕ, evalAt (t : K) p = u ^ t := by
  refine ⟨∑ j ∈ Finset.range m, Polynomial.C (((j.factorial : K)⁻¹) • (u - 1) ^ j) *
    (descPochhammer K j).map (algebraMap K E), fun t => ?_⟩
  have hterm (j : ℕ) : evalAt (t : K) (Polynomial.C (((j.factorial : K)⁻¹) • (u - 1) ^ j) *
      (descPochhammer K j).map (algebraMap K E)) = (u - 1) ^ j * (t.choose j : E) := by
    have h : evalAt (t : K) ((descPochhammer K j).map (algebraMap K E)) =
        algebraMap K E ((descPochhammer K j).eval (t : K)) := by
      change ((descPochhammer K j).map (algebraMap K E)).eval₂ (RingHom.id E) _ = _
      rw [Polynomial.eval₂_map, RingHom.id_comp, Polynomial.eval₂_hom]
    have h0 : (j.factorial : K) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [map_mul, evalAt_C, h, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
      Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ h0, one_mul, Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul']
  conv_rhs => rw [← sub_add_cancel u 1, (Commute.one_right (u - 1)).add_pow]
  simp only [map_sum, hterm, one_pow, mul_one]
  refine Finset.sum_congr_of_eq_on_inter (fun j _ hj => ?_) (fun j _ hj => ?_) fun _ _ _ => rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, mul_zero]
  · rw [pow_eq_zero_of_le (by simpa using hj) hu, zero_mul]

omit [CharZero K] in
private theorem coeff_zero_of_powers {p : Polynomial E} {a : E}
    (h : ∀ t : ℕ, evalAt (t : K) p = a ^ t) : p.coeff 0 = 1 := by
  simpa [evalAt_apply, Finset.sum_range_succ'] using h 0

variable {Γ : Type} [Group Γ] {ρ : Γ →* E} {m : ℕ}

-- Use the linear coefficient of the polynomial interpolating the powers as the logarithm.
variable (K) in
private def logarithms (ρ : Γ →* E) : Set E :=
  {x | ∃ (g : Γ) (p : Polynomial E), (∀ t : ℕ, evalAt (t : K) p = ρ g ^ t) ∧ p.coeff 1 = x}

-- Take the linear coefficient of conjugation by powers to obtain the bracket.
private theorem bracket_mem_span_logarithms (hρ : ∀ g, (ρ g - 1) ^ m = 0)
    {x s : E} (hx : x ∈ Submodule.span K (logarithms K ρ))
    (hs : s ∈ Submodule.span K (logarithms K ρ)) :
    x * s - s * x ∈ Submodule.span K (logarithms K ρ) := by
  let Y := logarithms K ρ
  have conj (g : Γ) : ρ g * s * ρ g⁻¹ ∈ Submodule.span K Y := by
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, p, hp, rfl⟩ := hx
      refine Submodule.subset_span
        ⟨g * h * g⁻¹, Polynomial.C (ρ g) * p * Polynomial.C (ρ g⁻¹), fun t => ?_, by simp⟩
      rw [map_mul, map_mul, evalAt_C, evalAt_C, hp, ← map_pow, ← map_pow, conj_pow, map_mul,
        map_mul]
    | zero => simp
    | add x y _ _ hx hy => simpa only [mul_add, add_mul] using add_mem hx hy
    | smul a x _ hx => simpa using Submodule.smul_mem _ a hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, p, hp, rfl⟩ := hx
    obtain ⟨q, hq⟩ := exists_powers K (hρ g⁻¹)
    have h1 : p * q = 1 := eq_of_forall_natCast (K := K) fun t => by
      rw [map_mul, hp, hq, ← map_pow, ← map_pow, ← map_mul, inv_pow, mul_inv_cancel, map_one,
        map_one]
    have h2 := congrArg (fun r => r.coeff 1) h1
    have h3 := coeff_mem_of_forall_natCast_mem (Submodule.span K Y) (p * Polynomial.C s * q)
      (fun t => by
        rw [map_mul, map_mul, evalAt_C, hp, hq, ← map_pow, ← map_pow, inv_pow]
        exact conj _) 1
    simp only [Polynomial.mul_coeff_one, coeff_zero_of_powers hp, coeff_zero_of_powers hq,
      one_mul, mul_one, Polynomial.coeff_one, one_ne_zero, ite_false, Polynomial.mul_coeff_zero,
      Polynomial.coeff_C, ite_true, zero_add] at h2 h3
    rwa [eq_neg_of_add_eq_zero_left h2, mul_neg, neg_add_eq_sub] at h3
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul, mul_add, add_sub_add_comm]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ a hx

private theorem pow_eq_zero_of_mem_span_logarithms (hρ : ∀ g, (ρ g - 1) ^ m = 0)
    {x : E} (hx : x ∈ Submodule.span K (logarithms K ρ)) : x ^ m = 0 := by
  let Y := logarithms K ρ
  -- Multiplying polynomials with constant term one adds their linear coefficients.
  have sums {x : E} (hx : x ∈ AddSubmonoid.closure Y) : ∃ p : Polynomial E,
      p.coeff 0 = 1 ∧ p.coeff 1 = x ∧ ∀ t : ℕ, ∃ g, evalAt (t : K) p = ρ g := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨g, p, hp, rfl⟩ := hx
      exact ⟨p, coeff_zero_of_powers hp, rfl, fun t => ⟨g ^ t, by rw [hp, map_pow]⟩⟩
    | zero => exact ⟨1, by simp, by simp [Polynomial.coeff_one], fun t => ⟨1, by simp⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, p0, rfl, hp⟩ := hx
      obtain ⟨q, q0, rfl, hq⟩ := hy
      refine ⟨p * q, by simp [p0, q0], by simp [Polynomial.mul_coeff_one, p0, q0, add_comm],
        fun t => ?_⟩
      obtain ⟨g, hg⟩ := hp t
      obtain ⟨h, hh⟩ := hq t
      exact ⟨g * h, by rw [map_mul, hg, hh, map_mul]⟩
  have nil {x : E} (hx : x ∈ AddSubmonoid.closure Y) : x ^ m = 0 := by
    obtain ⟨p, p0, rfl, hp⟩ := sums hx
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr (show (p - 1).coeff 0 = 0 by simp [p0])
    have h1 : (p - 1) ^ m = 0 := eq_of_forall_natCast (K := K) fun t => by
      obtain ⟨g, hg⟩ := hp t
      rw [map_pow, map_sub, map_one, hg, hρ, map_zero]
    have h2 : q.coeff 0 = p.coeff 1 := by
      rw [← Polynomial.coeff_X_mul, ← hq]
      simp [Polynomial.coeff_one]
    rw [hq, (Polynomial.commute_X q).mul_pow,
      (Polynomial.isRegular_X_pow m).left.mul_left_eq_zero_iff] at h1
    rw [← h2, ← Polynomial.constantCoeff_apply, ← map_pow, h1, map_zero]
  -- Extend the vanishing from natural to arbitrary coefficients one term at a time.
  have span (n : ℕ) (a : Fin n → K) (f : Fin n → E) (hf : ∀ i, f i ∈ Y) :
      ∀ z ∈ AddSubmonoid.closure Y, (∑ i, a i • f i + z) ^ m = 0 := by
    induction n with
    | zero => intro z hz; simpa using nil hz
    | succ n ih =>
      intro z hz
      have hF : (Polynomial.C (∑ i : Fin n, a i.succ • f i.succ + z) +
          Polynomial.X * Polynomial.C (f 0)) ^ m = 0 := eq_of_forall_natCast (K := K) fun t => by
        have := ih (fun i => a i.succ) (fun i => f i.succ) (fun i => hf _) (z + t • f 0)
          (add_mem hz (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (hf 0)) t))
        simpa [evalAt_C, evalAt_X, add_assoc, (Nat.cast_commute t (f 0)).eq] using this
      have := congrArg (evalAt (a 0)) hF
      rw [map_pow, map_add, map_mul, evalAt_C, evalAt_C, evalAt_X, ← Algebra.smul_def,
        map_zero] at this
      rwa [Fin.sum_univ_succ, add_assoc, add_comm]
  obtain ⟨n, a, f, rfl⟩ := Submodule.mem_span_set'.mp hx
  simpa using span n a (fun i => f i) (fun i => (f i).2) 0 (zero_mem _)

-- Since `p(0) = 1`, comparing coefficients in `p(2t) = p(t)²` recovers every higher coefficient
-- from the linear one: for degree `d ≥ 2` we can divide by `2 ^ d - 2` in characteristic zero.
private theorem sub_one_mem_of_logarithms (hρ : ∀ g, (ρ g - 1) ^ m = 0)
    (B : Submodule K E) (hlog : logarithms K ρ ⊆ B)
    (hmul : ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B) (g : Γ) : ρ g - 1 ∈ B := by
  obtain ⟨p, hp⟩ := exists_powers K (hρ g)
  have h0 := coeff_zero_of_powers hp
  have hdbl : p.comp (Polynomial.C 2 * Polynomial.X) = p * p :=
    eq_of_forall_natCast (K := K) fun t => by
      have : evalAt (t : K) (p.comp (Polynomial.C 2 * Polynomial.X)) =
          evalAt ((2 * t : ℕ) : K) p := by
        rw [Polynomial.comp, Polynomial.hom_eval₂, map_mul, evalAt_C, evalAt_X]
        have : (evalAt (t : K)).comp Polynomial.C = RingHom.id E := RingHom.ext (evalAt_C _)
        rw [this]
        change _ = p.eval₂ (RingHom.id E) (algebraMap K E _)
        rw [Nat.cast_mul, map_mul, Nat.cast_ofNat, map_ofNat]
      rw [this, hp, map_mul, hp, ← pow_add, two_mul]
  have hcoeff (n : ℕ) : p.coeff (n + 1) ∈ B := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · exact hlog ⟨g, p, hp, rfl⟩
      have heq := congrArg (fun r => r.coeff (n + 2)) hdbl
      simp only [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_mul] at heq
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', h0,
        one_mul, mul_one] at heq
      have hrec : ((2 : K) ^ (n + 2) - 2) • p.coeff (n + 2) =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff (x.1 + 1) * p.coeff (x.2 + 1) := by
        rw [sub_smul, sub_eq_iff_eq_add, two_smul, Algebra.smul_def, Algebra.commutes, map_pow,
          map_ofNat, heq]
        abel
      have hne : (2 : K) ^ (n + 2) - 2 ≠ 0 := sub_ne_zero.mpr (by
        have := Nat.one_le_two_pow (n := n)
        exact_mod_cast (show 2 ^ (n + 2) ≠ 2 by rw [pow_succ, pow_succ]; omega))
      rw [← inv_smul_smul₀ hne (p.coeff _), hrec]
      refine B.smul_mem _ (B.sum_mem fun x hx => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      exact hmul _ (ih _ (by omega)) _ (ih _ (by omega))
  have h1 := hp 1
  rw [evalAt_apply, Finset.sum_range_succ', h0, pow_one] at h1
  rw [← h1]
  simpa using B.sum_mem fun i _ => hcoeff i

end Values

private theorem boundedUnipotentGroupFinitelyStable_of (G : Subgroup (V ≃ₗ[K] V)) (m : ℕ)
    (hG : ∀ g ∈ G, ((g : V →ₗ[K] V) - 1) ^ m = 0) :
    HasStableSeries (G : Set (V ≃ₗ[K] V)) := by
  let ρ := (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := K) (M := V)).comp G.subtype
  have hρ : ∀ g, (ρ g - 1) ^ m = 0 := fun g => hG g g.2
  let S := Submodule.span K (logarithms K ρ)
  let L : LieSubalgebra K (Module.End K V) :=
    { S with
      lie_mem' := fun hx hy => by
        rw [Ring.lie_def]
        exact bracket_mem_span_logarithms hρ hx hy }
  obtain ⟨N, hN⟩ := LieAlgebra.BoundedEngel.Internal.prod_eq_zero_of_uniform L m
    fun _ hx => pow_eq_zero_of_mem_span_logarithms hρ hx
  let W (k : ℕ) : Submodule K V := S ^ k • ⊤
  have h0 : W 0 = ⊤ := by simp only [W, pow_zero, Submodule.one_smul]
  have hW (k : ℕ) : W (k + 1) = S • W k := by
    simp only [W, pow_succ']
    exact Submodule.smul_assoc S (S ^ k) ⊤
  have anti (k : ℕ) : W (k + 1) ≤ W k := by
    simp only [W, pow_succ]
    exact (Submodule.smul_assoc (S ^ k) S ⊤).le.trans (Submodule.smul_mono le_rfl le_top)
  have last : W N = ⊥ := by
    have : S ^ N = ⊥ := by
      rw [eq_bot_iff, ← Submodule.span_eq S, Submodule.span_pow, Submodule.span_le]
      intro x hx
      obtain ⟨f, rfl⟩ := Set.mem_pow.mp hx
      exact hN _ fun i => (f i).2
    simp only [W, this, Submodule.bot_smul]
  -- The operators sending each `W k` into `W (k + 1)` are closed under multiplication.
  let B : Submodule K (Module.End K V) :=
    { carrier := {x | ∀ k, ∀ w ∈ W k, x w ∈ W (k + 1)}
      add_mem' := fun hx hy k w hw => add_mem (hx k w hw) (hy k w hw)
      zero_mem' := fun k w _ => zero_mem _
      smul_mem' := fun a x hx k w hw => Submodule.smul_mem _ a (hx k w hw) }
  have hB := sub_one_mem_of_logarithms hρ B
    (fun _ hx k w hw => hW k ▸ Submodule.smul_mem_smul (Submodule.subset_span hx) hw)
    fun _ hx _ hy k w hw => anti _ (hx _ _ (hy _ _ hw))
  refine ⟨N, fun i => W (N - i), by simpa using last, by simpa using h0, ?_, ?_⟩ <;> intro i <;>
    have hi : N - (i : ℕ) = N - ((i : ℕ) + 1) + 1 := by omega
  · simpa only [Fin.val_castSucc, Fin.val_succ, hi] using anti _
  · intro g hg w hw
    simp only [Fin.val_castSucc, Fin.val_succ, hi] at hw ⊢
    exact hB ⟨g, hg⟩ _ w hw

end Internal

/-- The Archive's strengthening of Kourovka 2.63: such a group `G` is finitely stable, that is,
`G` itself has a finite stable series. -/
@[expose] public def boundedUnipotentGroupFinitelyStable : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
    (G : Subgroup (V ≃ₗ[K] V)) (m : ℕ), (∀ g ∈ G, ((g : V →ₗ[K] V) - 1) ^ m = 0) →
      HasStableSeries (G : Set (V ≃ₗ[K] V))

/--
Resolved true: the Kourovka Archive adds that such a group is even finitely stable, as follows from
Zel'manov (1990). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory:
The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem
2.63 (B. I. Plotkin); resolution: H. Heineken, Arch. Math. (Basel) 13 (1962), 29-37; E. I.
Zel'manov, Math. USSR-Sb. 66 (1990), no. 1, 159-168, Kourovka Archive, Problem 2.63: Yes, it must,
which follows from Heineken; moreover, such a group is even finitely stable, as follows from
Zel'manov, https://arxiv.org/abs/1401.0300v49.
-/
public theorem boundedUnipotentGroupFinitelyStable_holds :
    boundedUnipotentGroupFinitelyStable := by
  intro K _ _ V _ _ G m hG
  exact Internal.boundedUnipotentGroupFinitelyStable_of G m hG

/-!
## Local finite stability

UnsolvedMath record UM-00700133 (`KOU-2.63`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

/-- Kourovka 2.63 (B. I. Plotkin): a group `G` of automorphisms of a vector space over a field of
characteristic `0` all of whose elements are unipotent with uniformly bounded index
(`(g - 1)ᵐ = 0` for all `g ∈ G`, `m` fixed) is locally finitely stable: every finitely generated
subgroup of `G` has a finite stable series. -/
@[expose] public def boundedUnipotentGroupLocallyFinitelyStable : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
    (G : Subgroup (V ≃ₗ[K] V)) (m : ℕ), (∀ g ∈ G, ((g : V →ₗ[K] V) - 1) ^ m = 0) →
      ∀ s : Finset (V ≃ₗ[K] V), (s : Set (V ≃ₗ[K] V)) ⊆ G →
        HasStableSeries (Subgroup.closure (s : Set (V ≃ₗ[K] V)) : Set (V ≃ₗ[K] V))

/--
Over a field of characteristic zero, every finitely generated subgroup of a group of linear
automorphisms with uniformly bounded unipotency index has a finite stable series.

Source: The Kourovka Notebook, 21st issue, Problem 2.63 (not read; unverified).
Resolution: H. Heineken, Arch. Math. (Basel) 13 (1962), 29-37 (not read; unverified).
For finite stability of the whole group, E. I. Zel'manov, Math. USSR-Sb. 66 (1990), no. 1,
159-168 (not read; unverified).
-/
public theorem boundedUnipotentGroupLocallyFinitelyStable_holds :
    boundedUnipotentGroupLocallyFinitelyStable := by
  intro K _ _ V _ _ G m hG s hs
  exact boundedUnipotentGroupFinitelyStable_holds K V (Subgroup.closure ↑s) m
    fun g hg => hG g ((Subgroup.closure_le G).mpr hs hg)

end MathlibExt.GroupTheory.BoundedUnipotentGroupStableKourovka2Problem63Wanted
