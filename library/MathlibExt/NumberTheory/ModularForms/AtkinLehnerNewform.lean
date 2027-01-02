/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0

import Mathlib.Data.Nat.Squarefree
import MathlibExt.NumberTheory.ModularForms.AtkinLehnerProduct
import MathlibExt.NumberTheory.ModularForms.FrickeNewSubspace
import MathlibExt.NumberTheory.ModularForms.HeckeAlgebra
import MathlibExt.NumberTheory.ModularForms.MultiplicityOneGamma0
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0
import MathlibExt.NumberTheory.ModularForms.TraceGamma0Cosets
import MathlibExt.NumberTheory.ModularForms.TraceGamma0New

/-!
# Atkin–Lehner eigenvalues of weight-two newforms

Let `N = Q R` with `Q` squarefree and prime to `R`, and let `W = !![Q a, b; N, Q]`, `Q a - R b = 1`,
be the matrix of an Atkin–Lehner datum (`ModularForm.AtkinLehnerDatum`). For a normalized newform
`f = ∑ aₙ qⁿ` of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`),
`f ∣[2] W = (∏_{p ∣ Q} (-a_p)) f` (`CuspForm.IsGamma0Newform.alSlash_of_squarefree`).
This formalisation makes no claim of independence or priority.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
* S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level, with applications to
  Monsky's Hecke-stable filtration* (2022), §3.3.1, p. 6 (the statement
  `a_ℓ(f) = -ε(f) ℓ^((k-2)/2)` at squarefree level), and §4, (4.2), p. 8 (the trace identity).
-/

@[expose] public section

open Matrix UpperHalfPlane CongruenceSubgroup ModularForm ModularFormClass
open scoped MatrixGroups

namespace ModularForm.AtkinLehnerDatum

variable {N q : ℕ}

-- An integral matrix `A = !![q x, y; N z, q w]` of determinant `q` is `γ W` with `γ ∈ Γ₀(N)`.
-- Here `g = A h` in `GL(2, ℝ)`, so that `g = γ W h`.
private lemma exists_eq_mapGL_mul_alGL_mul [NeZero N] (W : AtkinLehnerDatum N q)
    {g h : GL (Fin 2) ℝ} (x y z w : ℤ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(q * x : ℝ), (y : ℝ); (N * z : ℝ), (q * w : ℝ)] * (h : Matrix (Fin 2) (Fin 2) ℝ))
    (hdet : (q : ℤ) * x * w - y * W.R * z = 1) :
    ∃ γ ∈ Gamma0 N, g = SpecialLinearGroup.mapGL ℝ γ * (W.alGL * h) := by
  let γ : SL(2, ℤ) :=
    ⟨!![q * x - y * W.R, y * W.a - x * W.b; N * (z - w), q * w * W.a - W.R * z * W.b], by
      rw [det_fin_two_of, W.hM_int]
      linear_combination (q * x * w - y * W.R * z) * W.bezout + hdet⟩
  refine ⟨γ, Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_, rfl⟩), Units.ext ?_⟩
  have hN : (N : ℝ) = q * W.R := by exact_mod_cast W.hM
  have hb : (q : ℝ) * W.a - W.R * W.b = 1 := by exact_mod_cast W.bezout
  rw [hg, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc]
  congr 1
  rw [alGL_coe, SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [γ, mat, Matrix.mul_apply, Fin.sum_univ_two, hN]
  · linear_combination -(q * x : ℝ) * hb
  · linear_combination -(y : ℝ) * hb
  · linear_combination -(q * W.R * z : ℝ) * hb
  · linear_combination -(q * w : ℝ) * hb

-- `q = γ W²` with `γ ∈ Γ₀(N)`.
private lemma exists_scalar_eq_mapGL_mul [NeZero N] (W : AtkinLehnerDatum N q) :
    ∃ γ ∈ Gamma0 N, GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (q : ℝ)
      (by exact_mod_cast W.q_pos.ne')) = SpecialLinearGroup.mapGL ℝ γ * (W.alGL * W.alGL) := by
  refine W.exists_eq_mapGL_mul_alGL_mul 1 (-W.b) (-1) W.a ?_ (by linear_combination W.bezout)
  have hN : (N : ℝ) = q * W.R := by exact_mod_cast W.hM
  have hb : (q : ℝ) * W.a - W.R * W.b = 1 := by exact_mod_cast W.bezout
  rw [alGL_coe, show ((GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (q : ℝ)
    (by exact_mod_cast W.q_pos.ne')) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.scalar (Fin 2) (q : ℝ) from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.natCast_apply, hN]
  · linear_combination -(q : ℝ) * hb
  · ring
  · ring
  · linear_combination -(q : ℝ) * hb

-- `W` normalizes `Γ₀(N)`.
private lemma alGL_mem_normalizer [NeZero N] (W : AtkinLehnerDatum N q) :
    W.alGL ∈ Subgroup.normalizer ((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) :
      Set (GL (Fin 2) ℝ)) := by
  have key : ∀ x ∈ (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ),
      W.alGL * x * W.alGL⁻¹ ∈ (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) := by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (Gamma0_mem.1 hγ)
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := (det_fin_two _).symm.trans γ.2
    rw [hc, W.hM_int] at hdet
    have hN : (N : ℝ) = q * W.R := by exact_mod_cast W.hM
    have hc' : (γ 1 0 : ℝ) = q * W.R * c := by rw [← hN]; exact_mod_cast hc
    obtain ⟨δ, hδ, h⟩ := W.exists_eq_mapGL_mul_alGL_mul (h := 1)
      (g := W.alGL * SpecialLinearGroup.mapGL ℝ γ) (W.a * γ 0 0 + W.b * W.R * c)
      (q * W.a * γ 0 1 + W.b * γ 1 1) (γ 0 0 + q * c) (W.R * γ 0 1 + γ 1 1) (by
        rw [Units.val_mul, Units.val_one, Matrix.mul_one, alGL_coe,
          SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mat, Matrix.mul_apply, Fin.sum_univ_two, hc', hN] <;> ring)
      (by linear_combination (q * W.a - W.R * W.b) * hdet + W.bezout)
    exact ⟨δ, hδ, by rw [h, mul_one, mul_inv_cancel_right]⟩
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨key x, fun hx => ?_⟩
  obtain ⟨γ, hγ, h⟩ := W.exists_scalar_eq_mapGL_mul
  have hc := GeneralLinearGroup.scalar_commute (n := Fin 2)
    (Units.mk0 (q : ℝ) (by exact_mod_cast W.q_pos.ne')) x
  rw [h] at hc
  have h2 : x = SpecialLinearGroup.mapGL ℝ γ * (W.alGL * (W.alGL * x * W.alGL⁻¹) * W.alGL⁻¹) *
      (SpecialLinearGroup.mapGL ℝ γ)⁻¹ := by
    calc x = SpecialLinearGroup.mapGL ℝ γ * (W.alGL * W.alGL) * x *
          (SpecialLinearGroup.mapGL ℝ γ * (W.alGL * W.alGL))⁻¹ := by
          rw [hc, mul_inv_cancel_right]
      _ = _ := by group
  rw [h2]
  have hm := Subgroup.mem_map_of_mem (SpecialLinearGroup.mapGL ℝ) hγ
  exact mul_mem (mul_mem hm (key _ hx)) (inv_mem hm)

-- A datum exists for each factorisation `N = q R` into coprime factors.
private lemma nonempty_of_isCoprime {R : ℕ} (hN : N = q * R) (h : IsCoprime (q : ℤ) (R : ℤ)) :
    Nonempty (AtkinLehnerDatum N q) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨⟨R, hN, u, -v, by linear_combination huv⟩⟩

end ModularForm.AtkinLehnerDatum

namespace CuspForm

section Operator

variable {N q p : ℕ} [NeZero N] {k : ℤ}

/-! ### The Atkin–Lehner operator on cusp forms on `Γ₀(N)` -/

-- The operator `f ↦ f ∣[k] W` on cusp forms on `Γ₀(N)`.
private noncomputable def atkinLehner (W : AtkinLehnerDatum N q) (k : ℤ) :
    CuspForm (Gamma0 N) k →ₗ[ℂ] CuspForm (Gamma0 N) k where
  toFun f := CuspForm.mcast rfl (CuspForm.translate f W.alGL)
    (Subgroup.conjAct_pointwise_smul_eq_self (inv_mem W.alGL_mem_normalizer)).symm
  map_add' f g := DFunLike.coe_injective <|
    show (⇑f + ⇑g) ∣[k] W.alGL = ⇑f ∣[k] W.alGL + ⇑g ∣[k] W.alGL from SlashAction.add_slash _ _ _ _
  map_smul' c f := DFunLike.coe_injective <| by
    have hpos : 0 < (W.alGL.det : ℝ) := by
      rw [W.val_det_alGL]
      exact_mod_cast W.q_pos
    change (c • ⇑f) ∣[k] W.alGL = c • (⇑f ∣[k] W.alGL)
    rw [smul_slash, UpperHalfPlane.σ, ite_eq_left hpos]
    rfl

private lemma coe_atkinLehner (W : AtkinLehnerDatum N q) (f : CuspForm (Gamma0 N) k) :
    ⇑(atkinLehner W k f) = ⇑f ∣[k] W.alGL := rfl

-- `f ∣ (A h) = (f ∣ W) ∣ h` for an integral `A = !![q x, y; N z, q w]` of determinant `q`.
private lemma slash_eq_slash_alGL_slash (W : AtkinLehnerDatum N q) (f : CuspForm (Gamma0 N) k)
    {g h : GL (Fin 2) ℝ} (x y z w : ℤ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(q * x : ℝ), (y : ℝ); (N * z : ℝ), (q * w : ℝ)] * (h : Matrix (Fin 2) (Fin 2) ℝ))
    (hdet : (q : ℤ) * x * w - y * W.R * z = 1) :
    ⇑f ∣[k] g = (⇑f ∣[k] W.alGL) ∣[k] h := by
  obtain ⟨γ, hγ, e⟩ := W.exists_eq_mapGL_mul_alGL_mul x y z w hg hdet
  rw [e, SlashAction.slash_mul, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

-- In weight two the operator is an involution.
private lemma atkinLehner_atkinLehner (W : AtkinLehnerDatum N q) (f : CuspForm (Gamma0 N) 2) :
    atkinLehner W 2 (atkinLehner W 2 f) = f := by
  obtain ⟨γ, hγ, e⟩ := W.exists_scalar_eq_mapGL_mul
  have h := slash_scalar_natCast 2 (N := q) (by exact_mod_cast W.q_pos.ne') ⇑f
  rw [e, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem _ hγ), SlashAction.slash_mul] at h
  exact DFunLike.coe_injective (h.trans (by simp))

-- In weight two the operator is self-adjoint for the Petersson pairing.
private lemma petersson_atkinLehner_left (W : AtkinLehnerDatum N q) (f g : CuspForm (Gamma0 N) 2) :
    petersson (atkinLehner W 2 f) g = petersson f (atkinLehner W 2 g) := by
  have hW : (0 : ℝ) < (GeneralLinearGroup.det W.alGL : ℝ) := by
    rw [W.val_det_alGL]
    exact_mod_cast W.q_pos
  have hneg : (-1 : SL(2, ℤ)) ∈ Gamma0 N := Gamma0_mem.2 (by simp)
  have hpt : UpperHalfPlane.petersson 2 ⇑(atkinLehner W 2 f) ⇑g =
      fun τ => UpperHalfPlane.petersson 2 ⇑f ⇑(atkinLehner W 2 g) (W.alGL • τ) := by
    funext τ
    rw [← petersson_slash_of_det_pos hW, ← coe_atkinLehner, ← coe_atkinLehner,
      atkinLehner_atkinLehner]
  rw [petersson_eq_integral, petersson_eq_integral, hpt]
  refine (setIntegral_gammaFundamentalSet_comp_smul hneg hneg W.alGL (fun γ hγ => ?_)
    (fun δ hδ => ?_) fun δ hδ τ => ?_).symm
  · obtain ⟨δ, hδ, h⟩ := (Subgroup.mem_normalizer_iff.1 W.alGL_mem_normalizer _).1
      (Subgroup.mem_map_of_mem (SpecialLinearGroup.mapGL ℝ) hγ)
    exact ⟨δ, hδ, by rw [h, inv_mul_cancel_right]⟩
  · obtain ⟨γ, hγ, h⟩ := (Subgroup.mem_normalizer_iff''.1 W.alGL_mem_normalizer _).1
      (Subgroup.mem_map_of_mem (SpecialLinearGroup.mapGL ℝ) hδ)
    exact ⟨γ, hγ, by rw [h, mul_assoc, mul_inv_cancel_left]⟩
  · rw [MulAction.compHom_smul_def (SpecialLinearGroup.mapGL ℝ) δ τ]
    exact SlashInvariantFormClass.petersson_smul (Subgroup.mem_map_of_mem _ hδ)

/-! ### The Atkin–Lehner operator on the old and new subspaces -/

-- `(g ∣ diag(d, 1)) ∣ W = g ∣ diag(p d, 1)` for `g` on `Γ₀(R)`, `d R ∣ N / p`.
private lemma atkinLehner_rescaleLin_of_dvd (hp : p ≠ 0) (W : AtkinLehnerDatum N p) {R d : ℕ}
    (hd : d * R ∣ W.R) (h : d * R ∣ N) (h' : p * d * R ∣ N) (g : CuspForm (Gamma0 R) k) :
    atkinLehner W k (rescaleLin h k g) = rescaleLin h' k g := by
  obtain ⟨e, he⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact NeZero.ne N (by simpa using h)
  have hR : (W.R : ℤ) = d * R * e := by exact_mod_cast he
  let γ : SL(2, ℤ) := ⟨!![W.a, W.b * d; (R : ℤ) * e, (p : ℤ)], by
    rw [det_fin_two_of]
    linear_combination W.bezout + W.b * hR⟩
  have : NeZero R := ⟨fun h0 => NeZero.ne N (by simpa [h0] using h)⟩
  have hγ : γ ∈ Gamma0 R :=
    Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨(e : ℤ), rfl⟩)
  have hm : heckeDiagMatrix d * W.alGL =
      SpecialLinearGroup.mapGL ℝ γ * heckeDiagMatrix (p * d) := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, val_heckeDiagMatrix hd0,
      val_heckeDiagMatrix (mul_ne_zero hp hd0), AtkinLehnerDatum.alGL_coe,
      SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γ, AtkinLehnerDatum.mat, Matrix.mul_apply, Fin.sum_univ_two, he] <;> ring
  apply DFunLike.coe_injective
  rw [coe_atkinLehner, coe_rescaleLin_apply, coe_rescaleLin_apply, ← SlashAction.slash_mul, hm,
    SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hγ)]

-- `(g ∣ diag(d, 1)) ∣ W = (g ∣ W') ∣ diag(d, 1)` for `g` on `Γ₀(p R)`, `d R ∣ N / p`.
private lemma atkinLehner_rescaleLin_of_dvd_mul (W : AtkinLehnerDatum N p) {R d : ℕ}
    [NeZero (p * R)] (hd : d * R ∣ W.R) (h : d * (p * R) ∣ N) (g : CuspForm (Gamma0 (p * R)) k) :
    ∃ g' : CuspForm (Gamma0 (p * R)) k, atkinLehner W k (rescaleLin h k g) = rescaleLin h k g' := by
  obtain ⟨e, he⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact NeZero.ne N (by simpa using h)
  have hR : (W.R : ℤ) = d * R * e := by exact_mod_cast he
  let W' : AtkinLehnerDatum (p * R) p := ⟨R, rfl, W.a, d * e * W.b, by
    linear_combination W.bezout + W.b * hR⟩
  refine ⟨atkinLehner W' k g, DFunLike.coe_injective ?_⟩
  rw [coe_atkinLehner, coe_rescaleLin_apply, coe_rescaleLin_apply, coe_atkinLehner,
    ← SlashAction.slash_mul]
  refine slash_eq_slash_alGL_slash W' g W.a (W.b * d) e 1 ?_ ?_
  · rw [Units.val_mul, val_heckeDiagMatrix hd0, AtkinLehnerDatum.alGL_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [AtkinLehnerDatum.mat, Matrix.mul_apply, Fin.sum_univ_two, he] <;> ring
  · linear_combination W.bezout + W.b * hR

-- For a prime `p` and `N = p M` with `p ∤ M`, the operator preserves the old subspace.
private lemma atkinLehner_mem_oldSubmoduleGamma0 (hp : p.Prime) (W : AtkinLehnerDatum N p)
    {f : CuspForm (Gamma0 N) 2} (hf : f ∈ oldSubmoduleGamma0 N 2) :
    atkinLehner W 2 f ∈ oldSubmoduleGamma0 N 2 := by
  have hle : oldSubmoduleGamma0 N 2 ≤ (oldSubmoduleGamma0 N 2).comap (atkinLehner W 2) := by
    refine iSup_le fun R => iSup_le fun d => iSup_le fun h => iSup_le fun hR => ?_
    rintro _ ⟨g, rfl⟩
    rw [Submodule.mem_comap]
    have hN := W.hM
    by_cases hpR : p ∣ R
    · obtain ⟨R', rfl⟩ := hpR
      have : NeZero (p * R') := ⟨fun h0 => NeZero.ne N (by simpa [h0] using h)⟩
      have hd : d * R' ∣ W.R := Nat.dvd_of_mul_dvd_mul_left hp.pos
        (by rw [← hN]; exact (dvd_of_eq (by ring)).trans h)
      obtain ⟨g', hg'⟩ := atkinLehner_rescaleLin_of_dvd_mul W hd h g
      rw [hg']
      exact rescaleLin_mem_oldSubmoduleGamma0 h hR g'
    · by_cases hpd : p ∣ d
      · obtain ⟨d', rfl⟩ := hpd
        have hd : d' * R ∣ W.R := Nat.dvd_of_mul_dvd_mul_left hp.pos
          (by rw [← hN]; exact (dvd_of_eq (by ring)).trans h)
        have h' : d' * R ∣ N := hd.trans ⟨p, hN.trans (mul_comm _ _)⟩
        rw [← atkinLehner_rescaleLin_of_dvd hp.ne_zero W hd h' h g, atkinLehner_atkinLehner]
        exact rescaleLin_mem_oldSubmoduleGamma0 h' hR g
      · have hd : d * R ∣ W.R := (((Nat.Prime.coprime_iff_not_dvd hp).2 hpd).mul_right
          ((Nat.Prime.coprime_iff_not_dvd hp).2 hpR)).symm.dvd_of_dvd_mul_left (hN ▸ h)
        have h' : p * d * R ∣ N := by
          rw [hN, mul_assoc]
          exact mul_dvd_mul_left p hd
        rw [atkinLehner_rescaleLin_of_dvd hp.ne_zero W hd h h' g]
        exact rescaleLin_mem_oldSubmoduleGamma0 h' hR g
  exact hle hf

-- For a prime `p` and `N = p M` with `p ∤ M`, the operator preserves the new subspace.
private lemma atkinLehner_mem_newSubmoduleGamma0 (hp : p.Prime) (W : AtkinLehnerDatum N p)
    {f : CuspForm (Gamma0 N) 2} (hf : f ∈ newSubmoduleGamma0 N 2) :
    atkinLehner W 2 f ∈ newSubmoduleGamma0 N 2 := fun h hh => by
  rw [← petersson_atkinLehner_left]
  exact hf _ (atkinLehner_mem_oldSubmoduleGamma0 hp W hh)

/-! ### The eigenvalue at an exact prime divisor -/

-- For a prime `p`, `N = p M` with `p ∤ M`, and `f` in the new subspace, `f ∣ W = -U_p f`.
private lemma heckeU_add_slash_alGL (hp : p.Prime) (W : AtkinLehnerDatum N p)
    {f : CuspForm (Gamma0 N) 2} (hf : f ∈ newSubmoduleGamma0 N 2) :
    heckeU 2 p ⇑f + ⇑f ∣[(2 : ℤ)] W.alGL = 0 := by
  have hN := W.hM
  have hR0 : NeZero W.R := ⟨fun h0 => NeZero.ne N (by rw [hN, h0, mul_zero])⟩
  have hRN : W.R ∣ N := ⟨p, hN.trans (mul_comm _ _)⟩
  have hne : W.R ≠ N := fun h => hp.one_lt.ne'
    (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne W.R)) (by rw [← hN, h, one_mul]))
  have hNr : (N : ℝ) = p * W.R := by exact_mod_cast hN
  let L : Fin p → SL(2, ℤ) := fun j =>
    ⟨!![1, 0; -((W.R : ℤ) * (j : ℕ)), 1], by simp [det_fin_two_of]⟩
  let δ : SL(2, ℤ) := ⟨!![W.a, W.b; (W.R : ℤ), (p : ℤ)], by
    rw [det_fin_two_of]
    linear_combination W.bezout⟩
  -- The trace of `f ∣ W_N` to `Γ₀(M)` is zero.
  have h1 : (0 : ℍ → ℂ) = ∑ j : Fin p, (⇑f ∣[(2 : ℤ)] frickeGL N) ∣[(2 : ℤ)]
      SpecialLinearGroup.mapGL ℝ (L j) +
        (⇑f ∣[(2 : ℤ)] frickeGL N) ∣[(2 : ℤ)] SpecialLinearGroup.mapGL ℝ δ := by
    have h := coe_trace_Gamma0_of_atkinLehnerDatum hp W (fricke N 2 f)
    rw [trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0 hRN hne
      (fricke_mem_newSubmoduleGamma0 hf)] at h
    exact h
  have h2 : (heckeU 2 p ⇑f + ⇑f ∣[(2 : ℤ)] W.alGL) ∣[(2 : ℤ)] frickeGL W.R = 0 := by
    rw [h1, SlashAction.add_slash, heckeU, SlashAction.sum_slash, Finset.sum_range]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← SlashAction.slash_mul, ← SlashAction.slash_mul]
      congr 1
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, val_heckeUpperMatrix hp.ne_zero, val_frickeGL, val_frickeGL,
        SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [L, Matrix.mul_apply, Fin.sum_univ_two, hNr, mul_comm]
    · refine (slash_eq_slash_alGL_slash W f (g := frickeGL N * SpecialLinearGroup.mapGL ℝ δ)
        1 (-1) (-W.b) W.a ?_ (by linear_combination W.bezout)).symm.trans
          (SlashAction.slash_mul _ _ _ _)
      rw [Units.val_mul, val_frickeGL, val_frickeGL,
        SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [δ, Matrix.mul_apply, Fin.sum_univ_two, hNr]
      ring
  exact (SlashAction.slash_eq_zero_iff _ _ _).1 h2

-- For a prime `p` and `N = p M` with `p ∤ M`, a normalized newform `f` has `f ∣ W = -a_p(f) f`.
private lemma IsGamma0Newform.slash_alGL_of_prime {f : CuspForm (Gamma0 N) 2}
    (hf : IsGamma0Newform f) (hp : p.Prime) (W : AtkinLehnerDatum N p) :
    ⇑f ∣[(2 : ℤ)] W.alGL = -qCoeff ⇑f p • ⇑f := by
  have hpN : p ∣ N := ⟨W.R, W.hM⟩
  have h0 := heckeU_add_slash_alGL hp W hf.1
  have hU : heckeULin 2 hpN f = -atkinLehner W 2 f :=
    DFunLike.coe_injective (eq_neg_of_add_eq_zero_left h0)
  have hnew : heckeULin 2 hpN f ∈ newSubmoduleGamma0 N 2 := by
    rw [hU]
    exact neg_mem (atkinLehner_mem_newSubmoduleGamma0 hp W hf.1)
  have h1 := hf.eq_smul_of_mem_newSubmoduleGamma0_of_heckeTLin_eq hnew fun ℓ hℓ hℓN => by
    have h := LinearMap.congr_fun (heckeTLin_heckeULin_comm 2 hℓ hℓN hpN).eq f
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hf.2.2 ℓ hℓ hℓN, map_smul] at h
    exact h
  rw [coe_heckeULin_apply, qCoeff_heckeU f (one_mem_strictPeriods_Gamma0 N) hp.ne_zero,
    coeffHeckeU_apply, one_mul] at h1
  have h2 : atkinLehner W 2 f = -(qCoeff ⇑f p • f) := by rw [← h1, hU, neg_neg]
  exact congrArg DFunLike.coe (h2.trans (neg_smul (qCoeff ⇑f p) f).symm)

end Operator

/-! ### Squarefree exact divisors -/

/-- **Atkin–Lehner eigenvalue at a squarefree exact divisor.** Let $N=QR$ be a factorisation
into positive coprime integers with $Q$ squarefree. Let $f$ be a weight-two cusp form on
$\Gamma_0(N)$ orthogonal to the old forms, with $a_1(f)=1$ and $T_p f=a_p(f)f$ for every prime
$p\nmid N$, where $a_n$ is the coefficient of $e^{2\pi i n z}$ at infinity. For any integers
$a,b$ with $Qa-Rb=1$, set $W=\left(\begin{smallmatrix}Qa&b\\N&Q\end{smallmatrix}\right)$.
Then

$$ (f\mid_2 W)(z)=\frac{Q}{(Nz+Q)^2}f\left(\frac{Qa z+b}{Nz+Q}\right)
=\left(\prod_{p\mid Q}(-a_p(f))\right)f(z) $$

on the upper half-plane. The product is over prime divisors and is $1$ for $Q=1$;
$R$ need not be squarefree. -/
theorem IsGamma0Newform.alSlash_of_squarefree
    {N Q : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : IsGamma0Newform f)
    (W : ModularForm.AtkinLehnerDatum N Q) (hQ : Squarefree Q) :
    ModularForm.alSlash W 2 ⇑f = (∏ p ∈ Q.primeFactors, -qCoeff ⇑f p) • ⇑f := by
  induction Q using induction_on_primes with
  | zero => exact absurd hQ not_squarefree_zero
  | one => rw [alSlash_eq_self_of_one, Nat.primeFactors_one, Finset.prod_empty, one_smul]
  | prime_mul p Q hp ih =>
    obtain ⟨hcop, -, hQ'⟩ := Nat.squarefree_mul_iff.1 hQ
    have hb := W.bezout
    push_cast at hb
    have hpQ : IsCoprime (p : ℤ) Q := Nat.isCoprime_iff_coprime.2 hcop
    -- Data at `p` and at `Q`.
    obtain ⟨W₁⟩ : Nonempty (AtkinLehnerDatum N p) :=
      AtkinLehnerDatum.nonempty_of_isCoprime (W.hM.trans (mul_assoc _ _ _)) <| by
        push_cast
        exact hpQ.mul_right ⟨Q * W.a, -W.b, by linear_combination hb⟩
    obtain ⟨W₂⟩ : Nonempty (AtkinLehnerDatum N Q) :=
      AtkinLehnerDatum.nonempty_of_isCoprime (W.hM.trans ((mul_assoc _ _ _).trans
        (Nat.mul_left_comm _ _ _))) <| by
        push_cast
        exact hpQ.symm.mul_right ⟨p * W.a, -W.b, by linear_combination hb⟩
    have hsmul : alSlash W₂ 2 (-qCoeff ⇑f p • ⇑f) = -qCoeff ⇑f p • alSlash W₂ 2 ⇑f :=
      congrArg DFunLike.coe ((atkinLehner W₂ 2).map_smul (-qCoeff ⇑f p) f)
    rw [← alSlash_alSlash_eq W₁ W₂ W f, alSlash_def W₁, hf.slash_alGL_of_prime hp W₁, hsmul,
      ih W₂ hQ', smul_smul, hcop.primeFactors_mul, hp.primeFactors,
      Finset.prod_union (by simpa [hp.primeFactors] using hcop.disjoint_primeFactors),
      Finset.prod_singleton]

end CuspForm

end
