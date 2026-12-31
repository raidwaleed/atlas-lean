/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteFieldLine.FrobeniusTrace
import MathlibExt.NumberTheory.FunctionField.ResidueFiber
import MathlibExt.NumberTheory.FunctionField.ResidueParameters
import MathlibExt.NumberTheory.FunctionField.ResidueCancellation

/-!
# Character moments in extensions

Choose a block length acting trivially on the units of the polynomial quotient.
Bounds for the orbit fibers over extension fields then control the character moments
on every positive multiple of a fixed integer.
-/

open Polynomial Matrix Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {F : Type*} [Field F] {m : F[X]}

/-- The multiplicative weight on polynomials obtained by passage to the quotient
modulo `m` and application of the character `χ`. -/
@[expose] public noncomputable def residueWeight (χ : MulChar (AdjoinRoot m) ℂ) : F[X] →* ℂ :=
  χ.toMonoidHom.comp (AdjoinRoot.mk m).toMonoidHom

private noncomputable def orbitClass (m : F[X]) {E : Type*} [Field E] [Algebra F E] (x : E) :
    AdjoinRoot m :=
  AdjoinRoot.mk m (minpoly F x ^ (Module.finrank F E / (minpoly F x).natDegree))

private lemma unit_of_not_root {E : Type*} [Field E] [Algebra F E] [Finite E]
    {x : E} (hx : (m.map (algebraMap F E)).eval x ≠ 0) : IsUnit (orbitClass m x) := by
  have hi := minpoly.irreducible (IsIntegral.of_finite F x)
  have hn : ¬ minpoly F x ∣ m := by
    rintro ⟨g, rfl⟩
    apply hx
    rw [eval_map_algebraMap, map_mul, minpoly.aeval, zero_mul]
  obtain ⟨a, b, hab⟩ := hi.coprime_iff_not_dvd.mpr hn
  have h := congrArg (AdjoinRoot.mk m) hab
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at h
  have hu : IsUnit (AdjoinRoot.mk m (minpoly F x)) :=
    isUnit_of_dvd_one ⟨_, h.symm.trans (mul_comm _ _)⟩
  rw [orbitClass, map_pow]
  exact hu.pow _

private lemma few_nonunits {K : Type*} [Field K] [Fintype K] [Algebra F K]
    [Fintype (AdjoinRoot m)] [DecidableEq (AdjoinRoot m)] (hm : m.Monic) (b : K) :
    #{x : K | ¬ IsUnit (orbitClass m (x + b))} ≤ m.natDegree := by
  classical
  let p := taylor b (m.map (algebraMap F K))
  have hp : p ≠ 0 := fun h => hm.ne_zero ((Polynomial.map_eq_zero_iff
    (algebraMap F K).injective).mp ((taylor_eq_zero b _).mp h))
  refine (card_le_degree_of_subset_roots (p := p) ?_).trans (by
    rw [show p = taylor b _ from rfl, natDegree_taylor]; exact natDegree_map_le)
  intro x hx
  apply (mem_roots hp).mpr
  rw [IsRoot, show p = taylor b _ from rfl, taylor_eval]
  by_contra h
  exact (mem_filter.mp hx).2 (unit_of_not_root h)

variable [Fintype F] {E : Type*} [Field E] [Fintype E] [Algebra F E]

omit [Fintype E] in
private lemma fiber_eq {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Finite K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    (ρ : AdjoinRoot m →ₐ[F] Matrix ι ι F) (x : K) (a : E) (n : ℕ)
    (hn : n = Module.finrank F K) (y : (AdjoinRoot m)ˣ)
    (hx : orbitClass m (x + algebraMap E K a) = y) :
    let T := fun z => (algebraMap F E).mapMatrix (ρ z)
    let U := orbitMatrix (Fintype.card F) (C.mapMatrix (T (AdjoinRoot.root m))) (X + C a) n
    let π := eval₂RingHom (algebraMap E K) x
    π.mapMatrix U = π.mapMatrix (C.mapMatrix (T y)) := by
  intro T U π
  have he (z : AdjoinRoot m) : π.mapMatrix (C.mapMatrix (T z)) =
      (algebraMap F K).mapMatrix (ρ z) := by
    apply Matrix.ext
    intro i j
    change eval₂ (algebraMap E K) x (C (algebraMap F E _)) = _
    rw [eval₂_C, ← IsScalarTower.algebraMap_apply F E K]
    rfl
  unfold U
  rw [map_orbitMatrix, he, he, hn, map_add, show π X = x by simp [π],
    show π (C a) = algebraMap E K a by simp [π], orbitMatrix_extension]
  rw [← hx]
  rfl

private lemma shifted_moment [DecidableEq F] {K : Type*} [Field K] [Fintype K] [Algebra F K]
    (χ : MulChar (AdjoinRoot m) ℂ) (b : K) :
    FiniteFieldLine.moment (residueWeight χ) (Module.finrank F K) =
      ∑ x : K, χ (orbitClass m (x + b)) := by
  rw [FiniteFieldLine.moment_sum (F := K)]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight b) (fun x => χ (orbitClass m x))).symm
  refine sum_congr rfl fun x _ => ?_
  simp only [orbitClass, map_pow]
  rfl

omit [Fintype E] in
private lemma uniform_bound [Finite E] [DecidableEq F] [Fintype (AdjoinRoot m)]
    [DecidableEq (AdjoinRoot m)]
    (hm : m.Monic) (χ : MulChar (AdjoinRoot m) ℂ) (hχ : χ ≠ 1)
    (e : ℕ) (he : 0 < e) (he' : ∀ u : (AdjoinRoot m)ˣ, u ^ e = u)
    (heE : Module.finrank F E = e) (a : E) (ha : (m.map (algebraMap F E)).eval a ≠ 0) :
    let r := Fintype.card (AdjoinRoot m)ˣ
    ∃ C : ℝ, ∀ (k : ℕ), 0 < k → ∀ (K : Type) [Field K] [Fintype K]
      [Algebra F K] [Algebra E K] [IsScalarTower F E K],
      k * r * e = Module.finrank F K →
      ‖FiniteFieldLine.moment (residueWeight χ) (k * r * e)‖ ≤
        C * Real.sqrt (Fintype.card K) := by
  intro r
  let := Fintype.ofFinite E
  let ρ := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hm)
  let v := (unit_of_not_root ha).unit
  have hr : 0 < r := Fintype.card_pos
  have hE : Fintype.card E = Fintype.card F ^ e := by
    rw [Module.card_eq_pow_finrank (K := F), heE]
  have hv : orbitMatrix (Fintype.card F) ((algebraMap F E).mapMatrix (ρ (AdjoinRoot.root m))) a e =
      (algebraMap F E).mapMatrix (ρ v) := by
    rw [← heE, orbitMatrix_extension]
    rfl
  obtain ⟨b, c, d, h⟩ := orbit_fiber_bound hm ρ (Algebra.leftMulMatrix_injective _) a v e r
    he hr he' hE pow_card_eq_one hv
  obtain ⟨C, _, hc⟩ := fiber_parameters r b c d hr
  refine ⟨C + m.natDegree, fun k hk K _ _ _ _ _ hn => ?_⟩
  let t := fun x : K => orbitClass m (x + algebraMap E K a)
  have hQ : Fintype.card K = Fintype.card F ^ (k * r * e) := by
    rw [hn, Module.card_eq_pow_finrank (K := F)]
  have ht (y : (AdjoinRoot m)ˣ) : (r : ℝ) * #{x : K | t x = y} ≤
      Fintype.card K + C * Real.sqrt (Fintype.card K) := by
    refine hc _ _ Fintype.card_pos ((card_filter_le _ _).trans_eq card_univ) ?_
    intro A B M hA hM hb hd
    apply h k A B M K (algebraMap E K) y _ (Nat.mul_pos (Nat.mul_pos hk hr) he) hQ hA hM hb hd
    exact fun x hx => fiber_eq ρ x a _ hn y (mem_filter.mp hx).2
  rw [hn, shifted_moment χ (algebraMap E K a)]
  refine (norm_sum_le_of_unit_fibers t χ hχ _ _ ht (few_nonunits hm _)).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
    (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := K))))

/-- For every nonprincipal character modulo a monic polynomial over a field of size `q`,
there is a positive integer `n` such that the prime power moments at all positive multiples
`n*k` are bounded in norm by a constant times `√q` to the power `n*k`. -/
public theorem moment_progression [DecidableEq F] (hm : m.Monic)
    (χ : MulChar (AdjoinRoot m) ℂ) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, ∀ k : ℕ, 0 < k →
      ‖FiniteFieldLine.moment (residueWeight χ) (n * k)‖ ≤
        C * Real.sqrt (Fintype.card F) ^ (n * k) := by
  classical
  let := hm.finite_adjoinRoot
  let := Module.finite_of_finite F (M := AdjoinRoot m)
  let := Fintype.ofFinite (AdjoinRoot m)
  let r := Fintype.card (AdjoinRoot m)ˣ
  have hr : 0 < r := Fintype.card_pos
  let e := r * m.natDegree + 1
  have he : 0 < e := Nat.succ_pos _
  have he' (u : (AdjoinRoot m)ˣ) : u ^ e = u := by
    unfold e
    rw [pow_succ, pow_mul, show u ^ r = 1 from pow_card_eq_one, one_pow, one_mul]
  obtain ⟨p, hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : NeZero e := ⟨he.ne'⟩
  let E := FiniteField.Extension F p e
  let := Fintype.ofFinite E
  have heE : Module.finrank F E = e := FiniteField.finrank_extension F p e
  have hcard : m.natDegree < Fintype.card E := by
    rw [Module.card_eq_pow_finrank (K := F), heE]
    have hle : m.natDegree ≤ e := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
    exact hle.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left Fintype.one_lt_card _))
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_natDegree_lt_card (m.map (algebraMap F E))
    (hm.map _).ne_zero (by rw [hm.natDegree_map, Cardinal.mk_fintype, Nat.cast_lt]; exact hcard)
  obtain ⟨C, hC⟩ := uniform_bound hm χ hχ e he he' heE a ha
  refine ⟨r * e, Nat.mul_pos hr he, C, fun k hk => ?_⟩
  let : NeZero (k * r) := ⟨(Nat.mul_pos hk hr).ne'⟩
  let : CharP E p := charP_of_injective_algebraMap' F p
  let K := FiniteField.Extension E p (k * r)
  let := Fintype.ofFinite K
  let := Algebra.compHom K (algebraMap F E)
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' rfl
  have hn : k * r * e = Module.finrank F K := by
    rw [← Module.finrank_mul_finrank F E K, heE,
      show Module.finrank E K = k * r from FiniteField.finrank_extension E p _, mul_comm]
  have hs : Real.sqrt (Fintype.card K) = Real.sqrt (Fintype.card F) ^ (k * r * e) := by
    rw [hn, Module.card_eq_pow_finrank (K := F), Nat.cast_pow]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm (Module.finrank F K) 2,
      pow_mul, Real.sq_sqrt (by positivity)]
  rw [show r * e * k = k * r * e by ring, ← hs]
  exact hC k hk K hn

end MetaMathlibExt.PolynomialCharacter
