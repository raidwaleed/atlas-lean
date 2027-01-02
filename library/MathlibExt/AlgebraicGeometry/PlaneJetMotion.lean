/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GenericPlanePoints
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Moving one point in plane interpolation

Over the ring of coordinate parameters, differentiate the coefficients with respect
to one parameter. On shifting the plane variables to a point, the derivative acquires
one extra term at the moving point. For a positive prescribed order, this extra term
vanishes in all degrees below that order minus one.
-/

namespace MathlibExt.PlaneInterpolation

noncomputable section

private abbrev P := MvPolynomial (Fin 2) Params

private def diff (k : Fin 10) (s : Fin 2) (g : P) : P :=
  .ofCoeff (Finsupp.mapRange (MvPolynomial.pderiv (k, s)) (map_zero _) g.coeff)

private theorem coeff_diff (k : Fin 10) (s : Fin 2) (g : P) (e : Fin 2 →₀ ℕ) :
    (diff k s g).coeff e = MvPolynomial.pderiv (k, s) (g.coeff e) := rfl

private theorem diff_add (k : Fin 10) (s : Fin 2) (g h : P) :
    diff k s (g + h) = diff k s g + diff k s h := by
  ext
  simp [coeff_diff]

private theorem diff_C (k : Fin 10) (s : Fin 2) (a : Params) :
    diff k s (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.pderiv (k, s) a) := by
  ext m
  rw [coeff_diff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split <;> simp

private theorem diff_mul_C (k : Fin 10) (s : Fin 2) (g : P) (a : Params) :
    diff k s (g * MvPolynomial.C a) =
      diff k s g * MvPolynomial.C a + g * MvPolynomial.C (MvPolynomial.pderiv (k, s) a) := by
  apply MvPolynomial.ext
  intro m
  rw [mul_comm g, mul_comm (diff _ _ _), mul_comm g]
  simp only [coeff_diff, MvPolynomial.coeff_C_mul, MvPolynomial.pderiv_mul,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_comm]

private theorem diff_mul_X (k : Fin 10) (s : Fin 2) (g : P) (j : Fin 2) :
    diff k s (g * MvPolynomial.X j) = diff k s g * MvPolynomial.X j := by
  ext m
  rw [coeff_diff, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X', coeff_diff]
  split <;> simp

private theorem chain (k i : Fin 10) (s : Fin 2) (g : P) :
    diff k s (planeShift (universal i) g) =
      planeShift (universal i) (diff k s g) +
        if i = k then MvPolynomial.pderiv s (planeShift (universal i) g) else 0 := by
  have hC (a : Params) : planeShift (universal i) (MvPolynomial.C a) = MvPolynomial.C a :=
    MvPolynomial.aeval_C _ _
  have hX (j : Fin 2) : planeShift (universal i) (MvPolynomial.X j) =
      MvPolynomial.X j + MvPolynomial.C (universal i j) := MvPolynomial.aeval_X _ _
  induction g using MvPolynomial.induction_on with
  | C a => simp [hC, diff_C]
  | add g h hg hh =>
    rw [map_add, diff_add, hg, hh, diff_add, map_add, map_add]
    split <;> ring
  | mul_X g j hg =>
    rw [map_mul, hX, mul_add, diff_add, diff_mul_X, diff_mul_C, hg, diff_mul_X, map_mul, hX]
    by_cases hi : i = k
    · subst i
      by_cases hj : j = s
      · subst j
        simp [universal]
        ring
      · simp [universal, hj]
        ring
    · simp [hi, universal]
      ring

private theorem diff_jet (k i : Fin 10) (s : Fin 2) (g : P) (a b : ℕ) :
    planeJet (universal i) a b (diff k s g) =
      MvPolynomial.pderiv (k, s) (planeJet (universal i) a b g) -
      if i = k then
        (planeShift (universal i) g).coeff (planeExp a b + Finsupp.single s 1) *
          ((planeExp a b s : Params) + 1)
      else 0 := by
  apply eq_sub_iff_add_eq.mpr
  have ht := congrArg (fun u : P => u.coeff (planeExp a b)) (chain k i s g)
  by_cases h : i = k <;>
    simpa only [h, ite_true, ite_false, coeff_diff, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using! ht.symm

private theorem exp_add (a b : ℕ) (s : Fin 2) :
    ∃ u v, planeExp a b + Finsupp.single s 1 = planeExp u v ∧ u + v = a + b + 1 := by
  fin_cases s
  · exact ⟨a + 1, b, by simp [planeExp, Finsupp.single_add, add_right_comm], by omega⟩
  · exact ⟨a, b + 1, by simp [planeExp, Finsupp.single_add, add_assoc], by omega⟩

private theorem exp_prev (a b : ℕ) (h : 0 < a + b) :
    ∃ (u v : ℕ) (s : Fin 2), planeExp u v + Finsupp.single s 1 = planeExp a b ∧
      u + v + 1 = a + b := by
  cases a with
  | succ a =>
    exact ⟨a, b, 0, by simp [planeExp, Finsupp.single_add, add_right_comm], by omega⟩
  | zero =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    exact ⟨0, b, 1, by simp [planeExp, Finsupp.single_add], by omega⟩

private theorem diff_orders {m : Fin 10 → ℕ} {g : P} (hp : ∀ i, VanishesTo (universal i) (m i) g)
    (k : Fin 10) (s : Fin 2) (i : Fin 10) :
    VanishesTo (universal i) (if i = k then m i - 1 else m i) (diff k s g) := by
  intro a b hab
  rw [diff_jet, hp i a b (by split at hab <;> omega), map_zero]
  split
  · rename_i hi
    obtain ⟨u, v, he, hd⟩ := exp_add a b s
    have hz : (planeShift (universal i) g).coeff (planeExp u v) = 0 :=
      hp i u v (by rw [ite_eq_left hi] at hab; omega)
    rw [he, hz, zero_mul, sub_zero]
  · rw [sub_zero]

private theorem diff_nonzero {g : P} {k : Fin 10} {t : ℕ} (ht : 0 < t)
    (hp : VanishesTo (universal k) t g) (hn : ¬VanishesTo (universal k) (t + 1) g) :
    ∃ s, ¬VanishesTo (universal k) t (diff k s g) := by
  unfold VanishesTo at hn
  push Not at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  have hle : t ≤ a + b := le_of_not_gt fun h => hne (hp a b h)
  obtain ⟨u, v, s, he, hd⟩ := exp_prev a b (by omega)
  refine ⟨s, fun hv => ?_⟩
  have hz := hv u v (by omega)
  rw [diff_jet, hp u v (by omega), map_zero, ite_eq_left rfl, he, zero_sub, neg_eq_zero] at hz
  have hpos : (planeExp u v s : Params) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hne hpos hz

private theorem specialize_orders {p : Fin 10 → Fin 2 → ℂ} (i : Fin 10)
    {m : ℕ} {g : P} (h : VanishesTo (universal i) m g) :
    VanishesTo (p i) m (MvPolynomial.map (values p) g) := by
  intro a b hab
  rw [← values_universal p i, planeJet_map, h a b hab, map_zero]

/-- At independent complex coordinates, assume a nonzero polynomial of degree below
`d` realizes the order bounds `m`, and no such polynomial can increase the positive
order `m k` by one while keeping the remaining bounds. Then a polynomial of the same
strict degree bound realizes exactly order `m k - 1` at `k` and retains the remaining
bounds. -/
public theorem Independent.motion {p : Fin 10 → Fin 2 → ℂ} (h : Independent p)
    {d : ℕ} {m : Fin 10 → ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hd : DegreeBelow d f) (hp : ∀ i, VanishesTo (p i) (m i) f)
    {k : Fin 10} (hk : 0 < m k)
    (hmax : ∀ u : MvPolynomial (Fin 2) ℂ, u ≠ 0 → DegreeBelow d u →
      (∀ i, VanishesTo (p i) (m i) u) → ¬VanishesTo (p k) (m k + 1) u) :
    ∃ u : MvPolynomial (Fin 2) ℂ, DegreeBelow d u ∧
      (∀ i, VanishesTo (p i) (if i = k then m i - 1 else m i) u) ∧
      ¬VanishesTo (p k) (m k) u := by
  obtain ⟨g, hg, hdg, hpg⟩ := h.specialize hf hd hp universal
  have he : Function.Injective (values p) := h
  have hn : MvPolynomial.map (values p) g ≠ 0 :=
    fun e => hg (MvPolynomial.map_injective _ he (e.trans (map_zero _).symm))
  have hl := hmax _ hn (hdg.map _) (fun i => specialize_orders i (hpg i))
  obtain ⟨s, hs⟩ := diff_nonzero hk (hpg k) (fun h' => hl (specialize_orders _ h'))
  refine ⟨MvPolynomial.map (values p) (diff k s g), DegreeBelow.map ?_ _,
    fun i => specialize_orders i (diff_orders hpg k s i), ?_⟩
  · intro a b hab
    rw [coeff_diff, hdg a b hab, map_zero]
  · intro hv
    apply hs
    intro a b hab
    apply he
    rw [← planeJet_map, values_universal, hv a b hab, map_zero]

end

end MathlibExt.PlaneInterpolation
