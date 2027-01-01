/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import MathlibExt.Algebra.Polynomial.BelyiPolynomials
import Mathlib.Algebra.Order.Field.Basic

/-!
# Moving finitely many rational points to `0`, `1` and `∞`

For a finite set `T` of points of `ℙ¹(ℚ) = OnePoint ℚ` there is a map `q : ℙ¹(ℚ) → ℙ¹(ℚ)` with
`q(T) ⊆ {0, 1, ∞}` that is a composite of fractional linear transformations with rational
coefficients (the action of `GL (Fin 2) ℚ`, `OnePoint.instGLAction`) and of the polynomial maps
`q₁ = c z ^ m (1 - z) ^ n`, `m, n ≥ 1` (`Polynomial.belyiPolynomial m n`, extended by `∞ ↦ ∞`:
`OnePoint.belyiPolynomialMap`). See `OnePoint.exists_isThreePointComposite_image_subset`.

The proof is an induction on the number of points of `T` outside `{0, 1, ∞}`. A point `r` of
`T \ {0, 1, ∞}` is moved into the open interval `(0, 1)` by the identity, `z ↦ 1 / z` or
`z ↦ z / (z - 1)`, which map `{0, 1, ∞}` into itself; there it is `m / (m + n)` with `m, n ≥ 1`,
and `q₁` sends `0` and `1` to `0`, `m / (m + n)` to `1` and `∞` to `∞`.

## References

* B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), no. 1, 253–265,
  arXiv:math/0108222v2, proof of Lemma (3.6), p. 11: the polynomials
  `q₁(z) = (m + n)^{m+n} / (m^m n^n) z^m (1 - z)^n ∈ ℚ[z]`, which map `0, m / (m + n), 1, ∞` onto
  `{0, 1, ∞}`, composed with fractional linear transformations, by induction on the number of
  points of `T`.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial Matrix

namespace OnePoint

-- Köck's polynomial `q₁ = c z ^ m (1 - z) ^ n` on `ℙ¹(ℚ)`, with `∞ ↦ ∞`.
noncomputable def belyiPolynomialMap (m n : ℕ) : OnePoint ℚ → OnePoint ℚ :=
  OnePoint.map fun z => (belyiPolynomial m n).eval z

-- The maps `ℙ¹(ℚ) → ℙ¹(ℚ)` built by composition from fractional linear transformations with
-- rational coefficients and the polynomials `q₁ = c z ^ m (1 - z) ^ n` with `m, n ≥ 1`.
inductive IsThreePointComposite : (OnePoint ℚ → OnePoint ℚ) → Prop
  | smul (g : GL (Fin 2) ℚ) : IsThreePointComposite fun x => g • x
  | belyi {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : IsThreePointComposite (belyiPolynomialMap m n)
  | comp {f g : OnePoint ℚ → OnePoint ℚ} :
      IsThreePointComposite f → IsThreePointComposite g → IsThreePointComposite (f ∘ g)

-- `x ∈ {0, 1, ∞}`.
private def IsZeroOneInfty (x : OnePoint ℚ) : Prop :=
  x = ((0 : ℚ) : OnePoint ℚ) ∨ x = ((1 : ℚ) : OnePoint ℚ) ∨ x = ∞

private lemma belyiPolynomialMap_isZeroOneInfty {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {x : OnePoint ℚ} (hx : IsZeroOneInfty x) : IsZeroOneInfty (belyiPolynomialMap m n x) := by
  rcases hx with rfl | rfl | rfl <;>
    simp [IsZeroOneInfty, belyiPolynomialMap, belyiPolynomial_eval_zero m n hm,
      belyiPolynomial_eval_one m n hn]

-- `z ↦ 1 / z`.
private noncomputable def invGL : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two_of])

-- `z ↦ z / (z - 1)`.
private noncomputable def divSubOneGL : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [det_fin_two_of])

private lemma invGL_smul_coe {r : ℚ} (hr : r ≠ 0) : invGL • (r : OnePoint ℚ) = ((1 / r : ℚ) :
    OnePoint ℚ) := by
  rw [smul_some_eq_ite, invGL, GeneralLinearGroup.val_mkOfDetNeZero]
  simp [hr]

private lemma divSubOneGL_smul_coe {r : ℚ} (hr : r ≠ 1) :
    divSubOneGL • (r : OnePoint ℚ) = ((r / (r - 1) : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite, divSubOneGL, GeneralLinearGroup.val_mkOfDetNeZero]
  have : r + -1 ≠ 0 := fun h => hr (by linarith)
  simp [this, sub_eq_add_neg]

private lemma invGL_isZeroOneInfty {x : OnePoint ℚ} (hx : IsZeroOneInfty x) :
    IsZeroOneInfty (invGL • x) := by
  rcases hx with rfl | rfl | rfl <;>
    simp only [smul_some_eq_ite, smul_infty_eq_ite] <;>
    rw [invGL, GeneralLinearGroup.val_mkOfDetNeZero] <;> simp [IsZeroOneInfty]

private lemma divSubOneGL_isZeroOneInfty {x : OnePoint ℚ} (hx : IsZeroOneInfty x) :
    IsZeroOneInfty (divSubOneGL • x) := by
  rcases hx with rfl | rfl | rfl <;>
    simp only [smul_some_eq_ite, smul_infty_eq_ite] <;>
    rw [divSubOneGL, GeneralLinearGroup.val_mkOfDetNeZero] <;> simp [IsZeroOneInfty]

-- A rational point other than `0` and `1` is moved into `(0, 1)` by a fractional linear
-- transformation that maps `{0, 1, ∞}` into itself.
private lemma exists_smul_mem_Ioo {r : ℚ} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    ∃ g : GL (Fin 2) ℚ, (∀ x, IsZeroOneInfty x → IsZeroOneInfty (g • x)) ∧
      ∃ s : ℚ, 0 < s ∧ s < 1 ∧ g • (r : OnePoint ℚ) = s := by
  rcases lt_or_gt_of_ne h0 with hr | hr
  · refine ⟨divSubOneGL, fun x hx => divSubOneGL_isZeroOneInfty hx, r / (r - 1), ?_, ?_,
      divSubOneGL_smul_coe h1⟩
    · exact div_pos_of_neg_of_neg hr (by linarith)
    · rw [div_lt_one_of_neg (by linarith)]
      linarith
  · rcases lt_or_gt_of_ne h1 with hr1 | hr1
    · exact ⟨1, fun x hx => by rwa [one_smul], r, hr, hr1, one_smul _ _⟩
    · refine ⟨invGL, fun x hx => invGL_isZeroOneInfty hx, 1 / r, by positivity, ?_,
        invGL_smul_coe h0⟩
      rw [div_lt_one (by linarith)]
      exact hr1

-- A rational `s ∈ (0, 1)` is `m / (m + n)` with `m, n ≥ 1`.
private lemma exists_eq_div_add {s : ℚ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ s = m / (m + n) := by
  have hnum := Rat.num_pos.2 hs0
  have hlt := Rat.num_lt_denom_iff.2 hs1
  refine ⟨s.num.toNat, s.den - s.num.toNat, by omega, by omega, ?_⟩
  rw [← Nat.cast_add, Nat.add_sub_of_le (by omega), ← Int.cast_natCast,
    Int.toNat_of_nonneg hnum.le, Rat.num_div_den]

/-- **Moving finitely many rational points to $0$, $1$ and $\infty$.** Let $T$ be a finite subset
of $\mathbb{P}^1(\mathbb{Q}) = \mathbb{Q} \cup \{\infty\}$. Then there is a rational function
$q \in \mathbb{Q}(z)$ with $q(T) \subset \{0, 1, \infty\}$ that is a composite of fractional
linear transformations $z \mapsto \frac{az + b}{cz + d}$ with $a, b, c, d \in \mathbb{Q}$ and
$ad - bc \ne 0$, and of polynomials $q_1 = c_{m,n} \, z^m (1 - z)^n$ with $m, n \ge 1$ and
$c_{m,n} = \frac{(m+n)^{m+n}}{m^m n^n}$.

Here $\mathbb{P}^1(\mathbb{Q})$ is `OnePoint ℚ`, and $q$ is recorded by the map it induces on
$\mathbb{P}^1(\mathbb{Q})$: `GL (Fin 2) ℚ` acts by fractional linear transformations
(`OnePoint.instGLAction`), $q_1$ is `Polynomial.belyiPolynomial m n` extended by
$\infty \mapsto \infty$ (`OnePoint.belyiPolynomialMap`), and the composites are
`OnePoint.IsThreePointComposite`. -/
theorem exists_isThreePointComposite_image_subset (T : Finset (OnePoint ℚ)) :
    ∃ q, IsThreePointComposite q ∧ ∀ t ∈ T,
      q t = ((0 : ℚ) : OnePoint ℚ) ∨ q t = ((1 : ℚ) : OnePoint ℚ) ∨ q t = ∞ := by
  classical
  let outside (S : Finset (OnePoint ℚ)) := S.filter fun x => ¬ IsZeroOneInfty x
  induction T using (measure fun S => (outside S).card).wf.induction with
  | h T ih =>
    by_cases hT : ∀ t ∈ T, IsZeroOneInfty t
    · exact ⟨_, .smul 1, by simpa [IsZeroOneInfty] using hT⟩
    push Not at hT
    obtain ⟨t, ht, htS⟩ := hT
    have ht_ne : t ≠ ∞ := fun h => htS (.inr (.inr h))
    obtain ⟨r, rfl⟩ := ne_infty_iff_exists.mp ht_ne
    have ⟨h0, h1⟩ : r ≠ 0 ∧ r ≠ 1 := by simpa [IsZeroOneInfty] using htS
    obtain ⟨g, hg, s, hs0, hs1, hgs⟩ := exists_smul_mem_Ioo h0 h1
    obtain ⟨m, n, hm, hn, rfl⟩ := exists_eq_div_add hs0 hs1
    let φ (x : OnePoint ℚ) := belyiPolynomialMap m n (g • x)
    have hφr : φ r = ((1 : ℚ) : OnePoint ℚ) := by
      simp [φ, hgs, belyiPolynomialMap, belyiPolynomial_eval_div]
    have hlt : (outside (T.image φ)).card < (outside T).card := by
      unfold outside
      rw [Finset.filter_image]
      refine lt_of_le_of_lt Finset.card_image_le (Finset.card_lt_card ?_)
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨r, Finset.mem_filter.2 ⟨ht, htS⟩, ?_⟩
      · exact Finset.monotone_filter_right T fun x _ hφx hx =>
          hφx (belyiPolynomialMap_isZeroOneInfty hm hn (hg x hx))
      · simp [hφr, IsZeroOneInfty]
    obtain ⟨q, hq, hqT⟩ := ih (T.image φ) hlt
    exact ⟨q ∘ φ, .comp hq (.comp (.belyi hm hn) (.smul g)),
      fun x hx => hqT _ (Finset.mem_image_of_mem _ hx)⟩

end OnePoint

end
