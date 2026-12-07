/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentProduct
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

/-!
# The actual mixed differential on bounded Laurent coefficients

At exponent j the factor is G(p+j)^(n-2j). The differential is the
original internal differential plus the mixed entry from exponent j-1.
It preserves every lower-support bound. Its square is earned locally
from the actual three-column negative model, so no inverse-limit or
homology outcome is supplied.

An actual normalized negative model is required at each ground weight.
The integer-indexed product is only the ambient space for writing rows;
the periodic complex below has bounded-below Laurent coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The literal weighted factor at a Laurent exponent. -/
abbrev factors (j : ℤ) : ModuleCat.{u} R := (G.weight (p + j)).X (n - 2 * j)

/-- The incoming mixed map from exponent j-1 with its original degree and weight transport. -/
def mixedEntry (j : ℤ) : factors G p n (j - 1) ⟶ factors G p (n + 1) j :=
  (G.epsilon (p + (j - 1))).v (n - 2 * (j - 1)) (n + 1 - 2 * j) (by omega) ≫
    eqToHom (by congr 2; omega)

/-- The actual d+uε rows on the ambient coefficient indexing product. -/
def ambient : ModuleCat.of R (∀ j : ℤ, factors G p n j) ⟶
    ModuleCat.of R (∀ j : ℤ, factors G p (n + 1) j) := ModuleCat.ofHom
  { toFun x j := (G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j) (x j) +
      mixedEntry G p n j (x (j - 1))
    map_add' := by intro x y; funext j; simp only [Pi.add_apply, map_add]; abel
    map_smul' := by
      intro r x
      funext j
      simp only [Pi.smul_apply, map_smul, smul_add, RingHom.id_apply] }

/-- The actual mixed rows preserve a genuine Laurent lower-support bound. -/
theorem ambient_supported {x : ∀ j : ℤ, factors G p n j} {k : ℕ}
    (hx : LaurentProduct.Supported (factors G p n) x k) :
    LaurentProduct.Supported (factors G p (n + 1)) (ambient G p n x) k := by
  intro j hj
  have hj' : j - 1 < -(k : ℤ) := by omega
  change (G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j) (x j) +
    mixedEntry G p n j (x (j - 1)) = 0
  rw [hx j hj, hx (j - 1) hj', map_zero, map_zero, add_zero]

/-- The actual mixed differential restricts to the bounded-below Laurent module. -/
def differential : LaurentProduct.laurent (factors G p n) ⟶
    LaurentProduct.laurent (factors G p (n + 1)) := ModuleCat.ofHom
  { toFun x := ⟨ambient G p n x.val, by
      obtain ⟨k, hk⟩ := x.property
      exact ⟨k, ambient_supported G p n hk⟩⟩
    map_add' := by intro x y; apply Subtype.ext; exact map_add _ _ _
    map_smul' := by intro r x; apply Subtype.ext; exact map_smul _ _ _ }

/-- The original three Laurent coefficients form their actual local three-column negative window. -/
def window (j : ℤ) (x : ∀ t : ℤ, factors G p n t) :
    FiniteColumns.term G (p + j - 2) (n - 2 * j + 4) 3 :=
  fun i =>
    have h : (p + (j + (i.val : ℤ) - 2), n - 2 * (j + (i.val : ℤ) - 2)) =
        (p + j - 2 + (i.val : ℤ), n - 2 * j + 4 - 2 * (i.val : ℤ)) :=
      Prod.ext (by omega) (by omega)
    let transport : factors G p n (j + (i.val : ℤ) - 2) ⟶
        (G.weight (p + j - 2 + (i.val : ℤ))).X (n - 2 * j + 4 - 2 * (i.val : ℤ)) :=
      eqToHom (congrArg (fun t : ℤ × ℤ => (G.weight t.1).X t.2) h)
    transport.hom (x (j + (i.val : ℤ) - 2))

private def reindex {w w' a a' : ℤ} (hw : w = w') (ha : a = a') :
    (G.weight w).X a ⟶ (G.weight w').X a' :=
  let h : (w, a) = (w', a') := Prod.ext hw ha
  eqToHom (congrArg (fun t : ℤ × ℤ => (G.weight t.1).X t.2) h)

private theorem reindex_refl_apply (w a : ℤ) (x : (G.weight w).X a) :
    (reindex G (rfl : w = w) (rfl : a = a)).hom x = x := by
  have h : reindex G (rfl : w = w) (rfl : a = a) = 𝟙 ((G.weight w).X a) :=
    eqToHom_refl ((G.weight w).X a) rfl
  exact (congrArg (fun f : (G.weight w).X a ⟶ (G.weight w).X a => f.hom x) h).trans
    (ModuleCat.id_apply ((G.weight w).X a) x)

private theorem reindex_row_data {v v' w w' a a' b b' c c' : ℤ}
    (hv : v = v') (hw : w = w') (ha : a = a') (hb : b = b') (hc : c = c')
    (hvw : v + 1 = w) (hvw' : v' + 1 = w')
    (hac : a + (-1 : ℤ) = c) (hac' : a' + (-1 : ℤ) = c')
    (x : (G.weight w).X b) (y : (G.weight v).X a) :
    (reindex G hw hc).hom
      (((G.weight w).d b c).hom x +
        (reindex G hvw rfl).hom (((G.epsilon v).v a c hac).hom y)) =
      ((G.weight w').d b' c').hom ((reindex G hw hb).hom x) +
        (reindex G hvw' rfl).hom
          (((G.epsilon v').v a' c' hac').hom ((reindex G hv ha).hom y)) := by
  cases hv
  cases hw
  cases ha
  cases hb
  cases hc
  simp only [reindex_refl_apply]

private theorem reindex_row (p n j q a i : ℤ)
    (hw : p + j = q + i) (hv : p + (j - 1) = q + (i - 1))
    (hb : n - 2 * j = a - 2 * i) (hc : n + 1 - 2 * j = a + 1 - 2 * i)
    (ha : n - 2 * (j - 1) = a - 2 * (i - 1))
    (x : factors G p n j) (y : factors G p n (j - 1)) :
    (reindex G hw hc).hom
      (((G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j)).hom x +
        (mixedEntry G p n j).hom y) =
      ((G.weight (q + i)).d (a - 2 * i) (a + 1 - 2 * i)).hom ((reindex G hw hb).hom x) +
        (mixedEntry G q a i).hom ((reindex G hv ha).hom y) := by
  have hvw : p + (j - 1) + 1 = p + j := by omega
  have hvw' : q + (i - 1) + 1 = q + i := by omega
  have hac : n - 2 * (j - 1) + (-1 : ℤ) = n + 1 - 2 * j := by omega
  have hac' : a - 2 * (i - 1) + (-1 : ℤ) = a + 1 - 2 * i := by omega
  exact reindex_row_data G hv hw ha hb hc hvw hvw' hac hac' x y

private theorem window_read (j : ℤ) (x : ∀ t : ℤ, factors G p n t) (i : Fin 3) {t : ℤ}
    (ht : t = j + (i.val : ℤ) - 2)
    (hw : p + t = p + j - 2 + (i.val : ℤ))
    (hd : n - 2 * t = n - 2 * j + 4 - 2 * (i.val : ℤ)) :
    window G p n j x i = (reindex G hw hd).hom (x t) := by
  subst t
  unfold window reindex
  rfl

private theorem eq_zero_of_reindex {w w' a a' : ℤ}
    (hw : w = w') (ha : a = a') (x : (G.weight w).X a)
    (h : (reindex G hw ha).hom x = 0) : x = 0 := by
  cases hw
  cases ha
  exact (reindex_refl_apply G w a x).symm.trans h

private theorem finite_one (x : FiniteColumns.Coefficients G p n 3) :
    (FiniteColumns.differential G p n 3).hom x (1 : Fin 3) =
      ((G.weight (p + 1)).d (n - 2 * 1) (n + 1 - 2 * 1)).hom (x (1 : Fin 3)) +
        (mixedEntry G p n 1).hom (x (0 : Fin 3)) := rfl

private theorem finite_two (x : FiniteColumns.Coefficients G p n 3) :
    (FiniteColumns.differential G p n 3).hom x (2 : Fin 3) =
      ((G.weight (p + 2)).d (n - 2 * 2) (n + 1 - 2 * 2)).hom (x (2 : Fin 3)) +
        (mixedEntry G p n 2).hom (x (1 : Fin 3)) := rfl

variable {G p n} (M : ∀ q : ℤ, NegativeCyclicModel G q)

include M in
/-- Every actual ambient row-square is the last entry of an earned three-column negative square. -/
theorem ambient_square (p n : ℤ) : ambient G p n ≫ ambient G p (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  refine funext fun (j : ℤ) => ?_
  let q := p + j - 2
  let a := n - 2 * j + 4
  let y : FiniteColumns.Coefficients G q a 3 := window G p n j x
  have h₂ : (FiniteColumns.differential G q (a + 1) 3).hom
      ((FiniteColumns.differential G q a 3).hom y) (2 : Fin 3) = 0 :=
    congrArg
      (fun f : FiniteColumns.term G q a 3 ⟶ FiniteColumns.term G q (a + 1 + 1) 3 =>
        f.hom y (2 : Fin 3)) (FiniteColumns.differential_square (M q) 3 a)
  let z : FiniteColumns.Coefficients G q (a + 1) 3 :=
    (FiniteColumns.differential G q a 3).hom y
  let u : ∀ t : ℤ, factors G p (n + 1) t := (ambient G p n).hom x
  have hw₀ : p + (j - 1 - 1) = q + 0 := by dsimp [q]; omega
  have hw₁ : p + (j - 1) = q + 1 := by dsimp [q]; omega
  have hw₂ : p + j = q + 2 := by dsimp [q]; omega
  have hd₀ : n - 2 * (j - 1 - 1) = a - 2 * 0 := by dsimp [a]; omega
  have hd₁ : n - 2 * (j - 1) = a - 2 * 1 := by dsimp [a]; omega
  have hd₂ : n - 2 * j = a - 2 * 2 := by dsimp [a]; omega
  have hd₁' : n + 1 - 2 * (j - 1) = a + 1 - 2 * 1 := by dsimp [a]; omega
  have hd₂' : n + 1 - 2 * j = a + 1 - 2 * 2 := by dsimp [a]; omega
  have hd₂'' : n + 1 + 1 - 2 * j = a + 1 + 1 - 2 * 2 := by dsimp [a]; omega
  have hy₀ : y (0 : Fin 3) = (reindex G hw₀ hd₀).hom (x (j - 1 - 1)) :=
    window_read G p n j x (0 : Fin 3) (by change j - 1 - 1 = j + 0 - 2; omega) hw₀ hd₀
  have hy₁ : y (1 : Fin 3) = (reindex G hw₁ hd₁).hom (x (j - 1)) :=
    window_read G p n j x (1 : Fin 3) (by change j - 1 = j + 1 - 2; omega) hw₁ hd₁
  have hy₂ : y (2 : Fin 3) = (reindex G hw₂ hd₂).hom (x j) :=
    window_read G p n j x (2 : Fin 3) (by change j = j + 2 - 2; omega) hw₂ hd₂
  have hz₁ : z (1 : Fin 3) = (reindex G hw₁ hd₁').hom (u (j - 1)) :=
    (finite_one G q a y).trans
      ((congr(((G.weight (q + 1)).d (a - 2 * 1) (a + 1 - 2 * 1)).hom $hy₁ +
        (mixedEntry G q a 1).hom $hy₀)).trans
        (reindex_row G p n (j - 1) q a 1 hw₁ hw₀ hd₁ hd₁' hd₀
          (x (j - 1)) (x (j - 1 - 1))).symm)
  have hz₂ : z (2 : Fin 3) = (reindex G hw₂ hd₂').hom (u j) :=
    (finite_two G q a y).trans
      ((congr(((G.weight (q + 2)).d (a - 2 * 2) (a + 1 - 2 * 2)).hom $hy₂ +
        (mixedEntry G q a 2).hom $hy₁)).trans
        (reindex_row G p n j q a 2 hw₂ hw₁ hd₂ hd₂' hd₁ (x j) (x (j - 1))).symm)
  have hRow := reindex_row G p (n + 1) j q (a + 1) 2 hw₂ hw₁ hd₂' hd₂'' hd₁'
    (u j) (u (j - 1))
  have hCongr :=
    congr(((G.weight (q + 2)).d (a + 1 - 2 * 2) (a + 1 + 1 - 2 * 2)).hom $hz₂ +
      (mixedEntry G q (a + 1) 2).hom $hz₁)
  have hTransport : (reindex G hw₂ hd₂'').hom ((ambient G p (n + 1)).hom u j) = 0 :=
    hRow.trans (hCongr.symm.trans ((finite_two G q (a + 1) z).symm.trans h₂))
  change (ambient G p (n + 1)).hom u j = 0
  exact eq_zero_of_reindex G hw₂ hd₂'' _ hTransport

include M in
/-- The periodic Laurent differential square is earned from actual finite negative windows. -/
theorem differential_square (p n : ℤ) : differential G p n ≫ differential G p (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  change (ambient G p (n + 1)).hom ((ambient G p n).hom x.val) =
    (0 : ∀ j : ℤ, factors G p (n + 1 + 1) j)
  have h := congrArg
    (fun f : ModuleCat.of R (∀ j : ℤ, factors G p n j) ⟶
        ModuleCat.of R (∀ j : ℤ, factors G p (n + 1 + 1) j) => f.hom x.val)
    (ambient_square M p n)
  exact h.trans (LinearMap.zero_apply x.val)

include M in
/-- The bounded-Laurent periodic cochain complex for the supplied normalized ground models. -/
def complex (p : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => LaurentProduct.laurent (factors G p n))
    (fun n => differential G p n) (fun n => differential_square M p n)

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential
