/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FraserKakeya
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Dvir's polynomial-method bound for finite-field Kakeya sets

Every Kakeya set `K` in `F_q ^ d` has at least `C_d * q ^ d` points for a constant
`C_d > 0` depending only on `d`. The Alon–Tao argument written out in Dvir's paper
(arXiv:0803.2336v3, Section 1.1) gives the explicit bound `Nat.choose (q + d - 2) d`.

## Main results

* `MathlibExt.Analysis.DvirKakeyaWanted.Analysis.DvirKakeya.dvir_kakeya_bound`:
  Dvir's polynomial-method bound for finite-field Kakeya sets.

Source: Z. Dvir, 'On the size of Kakeya sets in finite fields', J. Amer. Math. Soc. 22(4)
(2009), 1093–1097, https://doi.org/10.1090/s0894-0347-08-00607-3; theorem and section numbers
are those of the author's version arXiv:0803.2336v3 (2008), Theorem 1 and Theorem 3,
https://arxiv.org/abs/0803.2336v3.
-/

@[expose] public section

namespace MathlibExt.Analysis.DvirKakeyaWanted
namespace Analysis.DvirKakeya

open MathlibExt.Combinatorics.FraserKakeyaWanted.Combinatorics.FraserKakeyaProblem
open scoped BigOperators Nat

open Matrix (vecCons)
open MvPolynomial

/-- Over a field with `q` elements, a polynomial of total degree at most `q - 2` that vanishes at
`u + s • v` for every `s ≠ 0` also vanishes at `u`. -/
private theorem eval_eq_zero_of_line {σ F : Type*} [Field F] [Fintype F] {p : MvPolynomial σ F}
    (hp : p.totalDegree + 2 ≤ Fintype.card F) {u v : σ → F}
    (h : ∀ s : F, s ≠ 0 → eval (u + s • v) p = 0) : eval u p = 0 := by
  classical
  let P := aeval (fun i => Polynomial.C (v i) * Polynomial.X + Polynomial.C (u i)) p
  have hP (s : F) : P.eval s = eval (u + s • v) p :=
    (comp_aeval_apply _ (Polynomial.aeval s) p).trans
      (congrArg (aeval · p) (funext fun i => by simp [mul_comm s, add_comm]))
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P {0}ᶜ
    (fun s hs => by rw [hP, h s (by simpa using hs)])
    ((aeval_natDegree_le p le_rfl _ fun _ => Polynomial.natDegree_linear_le).trans_lt
      (by rw [Finset.card_compl, Finset.card_singleton]; omega))
  simpa [hP0] using (hP 0).symm

/-- Let `F` be a field with `q` elements, `K` a Kakeya set in `F ^ d` and `G` a homogeneous
polynomial of degree `m ≤ q - 2` in `d + 1` variables. If `G` vanishes at `(1, z)` for every
`z ∈ K`, then `G = 0`. Otherwise divide `G` by the largest power of the first variable that divides
it: the quotient vanishes at `(0, x)` for every `x`, so the first variable divides it once more. -/
private theorem eq_zero_of_isKakeya {d m : ℕ} {F : Type} [Field F] [Fintype F]
    (hm : m + 2 ≤ Fintype.card F) {K : Finset (Space F d)} (hK : IsKakeya (K : Set (Space F d)))
    {G : MvPolynomial (Fin (d + 1)) F} (hG : G.IsHomogeneous m)
    (h : ∀ z ∈ K, eval (vecCons 1 z) G = 0) : G = 0 := by
  by_contra hne
  obtain ⟨k, H, hH, rfl⟩ := WfDvdMonoid.max_power_factor (x := X 0) hne prime_X.irreducible
  have hdeg := (totalDegree_le_of_dvd_of_isDomain (dvd_mul_left H _) hne).trans hG.totalDegree_le
  -- if `K` contains the line through `y` in direction `x`, then for `s ≠ 0` the polynomial `G`
  -- vanishes at `(s, x + s • y) = s • (1, y + s⁻¹ • x)`
  have hinf (x : Space F d) : eval (vecCons 0 x) H = 0 := by
    obtain ⟨y, hy⟩ := hK x
    refine eval_eq_zero_of_line (by omega) (v := vecCons 1 y) fun s hs => ?_
    have hs' := hG.eval_smul s (vecCons 1 (y + s⁻¹ • x))
    rw [h _ (hy ⟨s⁻¹, rfl⟩)] at hs'
    simpa [hs, add_comm] using hs'
  -- `H(0, ·)` vanishes everywhere and has degree less than `q` in each variable, so it is zero
  refine hH ((map_dvd_iff (finSuccEquiv F d)).1 ?_)
  rw [finSuccEquiv_X_zero, Polynomial.X_dvd_iff]
  refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ) (fun i =>
    ((degreeOf_coeff_finSuccEquiv H i 0).trans (degreeOf_le_totalDegree H _)).trans_lt
      (by rw [Finset.card_univ]; omega)) fun x _ => ?_
  simpa [vecCons, eval_eq_eval_mv_eval', Polynomial.coeff_zero_eq_eval_zero] using hinf x

/-- Dvir's bound: a Kakeya set `K` in `F ^ d`, where `F` is a field with `q` elements, has at least
`Nat.choose (q + d - 2) d` points. This is the number of monomials of degree `q - 2` in `d + 1`
variables, and a homogeneous polynomial of degree `q - 2` in these variables is determined by its
values at the points `(1, z)` with `z ∈ K`. -/
private theorem kakeya_card_ge_choose (d : ℕ) (F : Type) [Field F] [Fintype F]
    (K : Finset (Space F d)) (hK : IsKakeya (K : Set (Space F d))) :
    Nat.choose (Fintype.card F + d - 2) d ≤ K.card := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 2 := Nat.exists_eq_add_of_le' Fintype.one_lt_card
  let ev : restrictSupport F {e : Fin (d + 1) →₀ ℕ | e.degree = m} →ₗ[F] (K → F) :=
    LinearMap.pi fun z => (aeval (vecCons 1 z.1)).toLinearMap ∘ₗ Submodule.subtype _
  have h := LinearMap.finrank_le_finrank_of_injective (f := ev)
    ((injective_iff_map_eq_zero ev).2 fun G hG => Subtype.ext (eq_zero_of_isKakeya hm.ge hK
      ((homogeneousSubmodule_eq_finsupp_supported _ F m).ge G.2) fun z hz => congrFun hG ⟨z, hz⟩))
  rwa [Module.finrank_eq_card_basis
      ((basisRestrictSupport F _).reindex (Sym.equivNatSum (Fin (d + 1)) m).symm),
    Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_coe,
    show d + 1 + m - 1 = d + m by omega, ← Nat.choose_symm_add,
    show d + m = Fintype.card F + d - 2 by omega] at h

/-- **Dvir's polynomial-method bound for finite-field Kakeya sets.** Let $d \ge 0$ and let $F_q$ be
a finite field with $q$ elements. Every Kakeya set $K \subseteq F_q^d$, that is, a set containing a
full affine line $\{a + t v : t \in F_q\}$ in every direction $v$, satisfies
$|K| \ge C_d q^d$ for a constant $C_d > 0$ depending only on $d$. Moreover, the proof of Theorem 3
of arXiv:0803.2336v3, an argument of N. Alon and T. Tao written out in Section 1.1 of that version,
gives the explicit bound $|K| \ge \binom{q+d-2}{d}$.

Dvir's Theorem 3 is the special case $d \ge 1$. For $d = 0$ the bound
holds trivially: $F_q^0$ is a single point and $K$ is nonempty, so $|K| = 1$, which is
$\binom{q-2}{0}$, and $C_0 = 1$ works.

The hypothesis is stated with `IsKakeya`, which quantifies over all directions including zero;
for $d \ge 1$ this is equivalent to asking only for nonzero directions, since a set
containing a line is nonempty. For $d = 0$, zero is the only direction, and the condition
says that $K$ is nonempty.

Source: Z. Dvir, 'On the size of Kakeya sets in finite fields', J. Amer. Math. Soc. 22(4)
(2009), 1093–1097, https://doi.org/10.1090/s0894-0347-08-00607-3; theorem and section numbers
are those of the author's version arXiv:0803.2336v3 (2008), Theorem 1 and Theorem 3,
https://arxiv.org/abs/0803.2336v3. -/
public theorem dvir_kakeya_bound {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] (K : Finset (Space F d)),
      IsKakeya (K : Set (Space F d)) →
        C * (Fintype.card F : ℝ) ^ d ≤ K.card ∧
        Nat.choose (Fintype.card F + d - 2) d ≤ K.card
    := by
  refine ⟨(2 ^ d * d !)⁻¹, by positivity, fun F _ _ K hK => ?_⟩
  have h := kakeya_card_ge_choose d F K hK
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  refine ⟨?_, h⟩
  -- the truncated difference below is `q - 1`, which is at least `q / 2`
  calc (2 ^ d * d ! : ℝ)⁻¹ * Fintype.card F ^ d = (Fintype.card F / 2) ^ d / d ! := by
        rw [div_pow]; field_simp
    _ ≤ (Fintype.card F + d - 2 + 1 - d : ℕ) ^ d / d ! := by
        gcongr
        rw [div_le_iff₀ two_pos]
        exact_mod_cast (by omega)
    _ ≤ (Fintype.card F + d - 2).choose d := Nat.pow_le_choose d _
    _ ≤ K.card := mod_cast h

end Analysis.DvirKakeya
end MathlibExt.Analysis.DvirKakeyaWanted
