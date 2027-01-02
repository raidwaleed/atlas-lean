/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import MathlibExt.Physics.SpinExchangeIdentity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Direct and exchange energies of two electrons

`direct_exchange_energies` computes, for two particles in orthonormal eigenvectors `a` and `b` of a
one-particle operator and an interaction that commutes with the swap of the particles, the
energies of the symmetric and the antisymmetric combination of `a ⊗ b` and `b ⊗ a`: they are
`εa + εb + J + K` and `εa + εb + J - K` with the direct integral `J` and the exchange integral `K`.
With spin it identifies the operator on the four antisymmetric states made from these two
combinations with the spin operator `(εa + εb + J) - (K / 2) (1 + σ₁ · σ₂)`.
-/

open Matrix Kronecker Complex

namespace MathlibExt.Physics

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The matrix that sends `χ` to `x ⊗ (B χ)`. -/
private def emb (x : n → ℂ) (B : Matrix m m ℂ) : Matrix (n × m) m ℂ :=
  Matrix.of fun p t => x p.1 * B p.2 t

omit [Fintype n] in
private theorem emb_mulVec (x : n → ℂ) (B : Matrix m m ℂ) (χ : m → ℂ) :
    emb x B *ᵥ χ = fun p => x p.1 * (B *ᵥ χ) p.2 := by
  ext p
  simp [emb, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private theorem kronecker_one_mul_emb [DecidableEq m] (A : Matrix n n ℂ) (y : n → ℂ)
    (C : Matrix m m ℂ) : (A ⊗ₖ (1 : Matrix m m ℂ)) * emb y C = emb (A *ᵥ y) C := by
  ext ⟨p, s⟩ t
  simp [emb, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

private theorem conjTranspose_emb_mul_emb (x z : n → ℂ) (B C : Matrix m m ℂ) :
    (emb x B)ᴴ * emb z C = (star x ⬝ᵥ z) • (Bᴴ * C) := by
  ext t t'
  simp only [emb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, dotProduct, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The scalar `1 / √2` squares to `1 / 2`. -/
private theorem invSqrtTwo_mul_self : (((√2 : ℝ) : ℂ))⁻¹ * (((√2 : ℝ) : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem star_invSqrtTwo : star (((√2 : ℝ) : ℂ))⁻¹ = (((√2 : ℝ) : ℂ))⁻¹ := by
  simp [Complex.conj_ofReal]

/-- Expansion of a matrix element between combinations of two vectors. -/
private theorem combination_element (A : Matrix n n ℂ) (u w : n → ℂ) {s : ℂ} (hs : star s = s)
    (t : ℂ) :
    star ((((√2 : ℝ) : ℂ))⁻¹ • (u + s • w)) ⬝ᵥ (A *ᵥ ((((√2 : ℝ) : ℂ))⁻¹ • (u + t • w))) =
      (1 / 2) * (star u ⬝ᵥ (A *ᵥ u) + t * (star u ⬝ᵥ (A *ᵥ w)) + s * (star w ⬝ᵥ (A *ᵥ u)) +
        s * t * (star w ⬝ᵥ (A *ᵥ w))) := by
  rw [star_smul, star_add, star_smul, hs, star_invSqrtTwo, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul]
  simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul]
  linear_combination (star u ⬝ᵥ (A *ᵥ u) + t * (star u ⬝ᵥ (A *ᵥ w)) + s * (star w ⬝ᵥ (A *ᵥ u)) +
    s * t * (star w ⬝ᵥ (A *ᵥ w))) * invSqrtTwo_mul_self

/-- **Direct and exchange energies of two electrons.** Let `ι` be a finite set of orbital labels.
Vectors of one particle are functions `ι → ℂ`, vectors of two particles are functions `ι × ι → ℂ`,
the inner product of `x` and `y` is `star x ⬝ᵥ y`, and `(u ⊗ v) (i, j) = u i * v j`. Let `P` be the
swap, `(P Ψ) (i, j) = Ψ (j, i)`, let `h` and `V` be Hermitian matrices on one and on two particles
with `P V = V P`, and `H = h ⊗ 1 + 1 ⊗ h + V`. Let `a` and `b` be orthonormal with `h a = εa a` and
`h b = εb b`, and put `Ψ₊ = (a ⊗ b + b ⊗ a) / √2`, `Ψ₋ = (a ⊗ b - b ⊗ a) / √2`,
`J = ⟨a ⊗ b, V (a ⊗ b)⟩` and `K = ⟨b ⊗ a, V (a ⊗ b)⟩`. Then:

1. `J` and `K` are real, `Ψ₊` and `Ψ₋` have norm `1`, `P Ψ₊ = Ψ₊`, `P Ψ₋ = -Ψ₋` and
   `⟨Ψ₊, H Ψ₋⟩ = 0`;
2. `⟨Ψ₊, H Ψ₊⟩ = εa + εb + J + K` and `⟨Ψ₋, H Ψ₋⟩ = εa + εb + J - K`;
3. if `V` is the multiplication by a real function `v`, which is then symmetric because `V` commutes
   with `P`, then `J = ∑ i, ∑ j, v i j * ‖a i‖ ^ 2 * ‖b j‖ ^ 2` and
   `K = ∑ i, ∑ j, v i j * ρ i * conj (ρ j)` with `ρ i = a i * conj (b i)`;
4. let `Sym` and `Anti` be the triplet and the singlet subspace of the spin space
   `ℂ² ⊗ ℂ² = (Fin 2 × Fin 2 → ℂ)`, and `W` the span of the `Ψ₊ ⊗ χ` with `χ` in `Anti` and the
   `Ψ₋ ⊗ χ` with `χ` in `Sym`. Then `W` has dimension `4`, and its elements change sign when the
   orbital and the spin labels are exchanged together. There is an isometry `T` from the spin space
   onto `W` with `T χ = Ψ₊ ⊗ χ` on `Anti` and `T χ = Ψ₋ ⊗ χ` on `Sym`, and the compression of
   `H ⊗ 1` to `W`, carried to the spin space by `T`, is
   `Tᴴ (H ⊗ 1) T = (εa + εb + J) - (K / 2) (1 + σ₁ · σ₂)`, where `σ₁ · σ₂ = ∑ k, σ k ⊗ₖ σ k` with
   the Pauli matrices `σ k`.

The eigenvalues `εa` and `εb` are given as complex numbers. The proof does not use that `h` is
Hermitian, which is part of the physical setting and makes `εa` and `εb` real. The statement gives
exact expectation values, and says nothing on the sign of `K` or on the eigenvalues of `H`.

Source: "Exchange interaction", Wikipedia, revision 1384732881, the sections on the exchange of
spatial coordinates and on the inclusion of spin, for two electrons in space. The form with finitely
many orbital labels is derived here. -/
public theorem direct_exchange_energies {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (_hh : h.IsHermitian) {V P : Matrix (ι × ι) (ι × ι) ℂ} (hV : V.IsHermitian)
    (hP : ∀ (Ψ : ι × ι → ℂ) (p : ι × ι), (P *ᵥ Ψ) p = Ψ p.swap) (hPV : P * V = V * P)
    {a b : ι → ℂ} (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0)
    {εa εb : ℂ} (hεa : h *ᵥ a = εa • a) (hεb : h *ᵥ b = εb • b) :
    let H : Matrix (ι × ι) (ι × ι) ℂ :=
      h ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h + V
    let ab : ι × ι → ℂ := fun p => a p.1 * b p.2
    let ba : ι × ι → ℂ := fun p => b p.1 * a p.2
    let Ψp : ι × ι → ℂ := (((√2 : ℝ) : ℂ))⁻¹ • (ab + ba)
    let Ψm : ι × ι → ℂ := (((√2 : ℝ) : ℂ))⁻¹ • (ab - ba)
    let J : ℂ := star ab ⬝ᵥ (V *ᵥ ab)
    let K : ℂ := star ba ⬝ᵥ (V *ᵥ ab)
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]
    let σσ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ k : Fin 3, σ k ⊗ₖ σ k
    let tp : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Fin 2 × Fin 2 → ℂ := fun u v p => u p.1 * v p.2
    let up : Fin 2 → ℂ := ![1, 0]
    let dn : Fin 2 → ℂ := ![0, 1]
    let Sym : Submodule ℂ (Fin 2 × Fin 2 → ℂ) :=
      Submodule.span ℂ {tp up up, tp dn dn, tp up dn + tp dn up}
    let Anti : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := Submodule.span ℂ {tp up dn - tp dn up}
    let tensor : (ι × ι → ℂ) → (Fin 2 × Fin 2 → ℂ) → (ι × ι) × (Fin 2 × Fin 2) → ℂ :=
      fun Ψ χ p => Ψ p.1 * χ p.2
    let W : Submodule ℂ ((ι × ι) × (Fin 2 × Fin 2) → ℂ) :=
      Submodule.span ℂ (tensor Ψp '' Anti ∪ tensor Ψm '' Sym)
    (J.im = 0 ∧ K.im = 0 ∧ ‖WithLp.toLp 2 Ψp‖ = 1 ∧ ‖WithLp.toLp 2 Ψm‖ = 1 ∧
      P *ᵥ Ψp = Ψp ∧ P *ᵥ Ψm = -Ψm ∧ star Ψp ⬝ᵥ (H *ᵥ Ψm) = 0) ∧
    (star Ψp ⬝ᵥ (H *ᵥ Ψp) = εa + εb + J + K ∧ star Ψm ⬝ᵥ (H *ᵥ Ψm) = εa + εb + J - K) ∧
    (∀ v : ι → ι → ℝ, V = Matrix.diagonal (fun p => (v p.1 p.2 : ℂ)) →
      J = ∑ i, ∑ j, (v i j : ℂ) * (‖a i‖ : ℂ) ^ 2 * (‖b j‖ : ℂ) ^ 2 ∧
      K = ∑ i, ∑ j, (v i j : ℂ) * (a i * star (b i)) * star (a j * star (b j))) ∧
    (Module.finrank ℂ W = 4 ∧
      (∀ w ∈ W, ∀ (p : ι × ι) (s : Fin 2 × Fin 2), w (p.swap, s.swap) = -w (p, s)) ∧
      ∃ T : Matrix ((ι × ι) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ,
        (∀ χ ∈ Anti, T *ᵥ χ = tensor Ψp χ) ∧ (∀ χ ∈ Sym, T *ᵥ χ = tensor Ψm χ) ∧
        Tᴴ * T = 1 ∧ LinearMap.range T.mulVecLin = W ∧
        Tᴴ * (H ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) * T =
          (εa + εb + J) • 1 - (K / 2) • (1 + σσ)) := by
  intro H ab ba Ψp Ψm J K σ σσ tp up dn Sym Anti tensor W
  -- The swap exchanges the two products, preserves inner products and commutes with `V`.
  have hSwapDot (x y : ι × ι → ℂ) :
      star (fun p : ι × ι => x p.swap) ⬝ᵥ (fun p : ι × ι => y p.swap) = star x ⬝ᵥ y :=
    (Equiv.prodComm ι ι).sum_comp fun p => star (x p) * y p
  have hSwapV (x : ι × ι → ℂ) : V *ᵥ (fun p : ι × ι => x p.swap) = fun p => (V *ᵥ x) p.swap := by
    have hx : (fun p : ι × ι => x p.swap) = P *ᵥ x := funext fun p => (hP x p).symm
    rw [hx, Matrix.mulVec_mulVec, ← hPV, ← Matrix.mulVec_mulVec]
    exact funext fun p => hP _ p
  have hba : ba = fun p => ab p.swap := funext fun p => mul_comm _ _
  have hab' : ab = fun p => ba p.swap := funext fun p => mul_comm _ _
  have hJ' : star ba ⬝ᵥ (V *ᵥ ba) = J := by
    change _ = star ab ⬝ᵥ (V *ᵥ ab)
    rw [hba, hSwapV ab, hSwapDot ab (V *ᵥ ab)]
  have hK' : star ab ⬝ᵥ (V *ᵥ ba) = K := by
    calc star ab ⬝ᵥ (V *ᵥ ba)
        = star (fun p : ι × ι => ba p.swap) ⬝ᵥ (V *ᵥ fun p : ι × ι => ab p.swap) := by
          rw [← hab', ← hba]
      _ = star ba ⬝ᵥ (V *ᵥ ab) := by rw [hSwapV ab, hSwapDot ba (V *ᵥ ab)]
  have hAdj (x y : ι × ι → ℂ) : star (star x ⬝ᵥ (V *ᵥ y)) = star y ⬝ᵥ (V *ᵥ x) := by
    rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hV.eq, ← Matrix.dotProduct_mulVec]
  have hJr : J.im = 0 := Complex.conj_eq_iff_im.mp (hAdj ab ab)
  have hKr : K.im = 0 := Complex.conj_eq_iff_im.mp ((hAdj ba ab).trans hK')
  have hTensorDot (x y z w : ι → ℂ) :
      star (fun p : ι × ι => x p.1 * y p.2) ⬝ᵥ (fun p => z p.1 * w p.2) =
        (star x ⬝ᵥ z) * (star y ⬝ᵥ w) := by
    simp only [dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hba0 : star b ⬝ᵥ a = 0 := by
    have h0 := congrArg star hab
    rwa [Matrix.star_dotProduct, star_star, star_zero] at h0
  have hG₁ : star ab ⬝ᵥ ab = 1 := (hTensorDot a b a b).trans (by rw [ha, hb, one_mul])
  have hG₂ : star ba ⬝ᵥ ba = 1 := (hTensorDot b a b a).trans (by rw [ha, hb, one_mul])
  have hG₃ : star ab ⬝ᵥ ba = 0 := (hTensorDot a b b a).trans (by rw [hab, zero_mul])
  have hG₄ : star ba ⬝ᵥ ab = 0 := (hTensorDot b a a b).trans (by rw [hba0, zero_mul])
  -- Both products are eigenvectors of `h ⊗ 1 + 1 ⊗ h`.
  have hOne (x y : ι → ℂ) (s t : ℂ) (hx : h *ᵥ x = s • x) (hy : h *ᵥ y = t • y) :
      (h ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h) *ᵥ (fun p : ι × ι => x p.1 * y p.2) =
        (s + t) • fun p => x p.1 * y p.2 := by
    ext ⟨i, j⟩
    have hi := congrFun hx i
    have hj := congrFun hy j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi hj
    have h₁ : ∑ q : ι × ι, (h ⊗ₖ (1 : Matrix ι ι ℂ)) (i, j) q * (x q.1 * y q.2) =
        (∑ k, h i k * x k) * y j := by
      simp [Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul, mul_assoc]
    have h₂ : ∑ q : ι × ι, ((1 : Matrix ι ι ℂ) ⊗ₖ h) (i, j) q * (x q.1 * y q.2) =
        x i * ∑ k, h j k * y k := by
      simp [Fintype.sum_prod_type, Matrix.one_apply, Finset.mul_sum, mul_left_comm]
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib, h₁, h₂,
      hi, hj, Pi.smul_apply, smul_eq_mul]
    ring
  have hHab : H *ᵥ ab = (εa + εb) • ab + V *ᵥ ab := by
    have h₀ : (h ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h) *ᵥ ab = (εa + εb) • ab :=
      hOne a b εa εb hεa hεb
    change (_ + V) *ᵥ ab = _
    rw [Matrix.add_mulVec, h₀]
  have hHba : H *ᵥ ba = (εa + εb) • ba + V *ᵥ ba := by
    have h₀ : (h ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h) *ᵥ ba = (εb + εa) • ba :=
      hOne b a εb εa hεb hεa
    change (_ + V) *ᵥ ba = _
    rw [Matrix.add_mulVec, h₀, add_comm εb]
  have hE₁ : star ab ⬝ᵥ (H *ᵥ ab) = εa + εb + J := by
    rw [hHab, dotProduct_add, dotProduct_smul, hG₁, smul_eq_mul, mul_one]
  have hE₂ : star ba ⬝ᵥ (H *ᵥ ba) = εa + εb + J := by
    rw [hHba, dotProduct_add, dotProduct_smul, hG₂, hJ', smul_eq_mul, mul_one]
  have hE₃ : star ab ⬝ᵥ (H *ᵥ ba) = K := by
    rw [hHba, dotProduct_add, dotProduct_smul, hG₃, hK', smul_zero, zero_add]
  have hE₄ : star ba ⬝ᵥ (H *ᵥ ab) = K := by
    rw [hHab, dotProduct_add, dotProduct_smul, hG₄, smul_zero, zero_add]
  have hp : Ψp = (((√2 : ℝ) : ℂ))⁻¹ • (ab + (1 : ℂ) • ba) := by simp only [Ψp, one_smul]
  have hm : Ψm = (((√2 : ℝ) : ℂ))⁻¹ • (ab + (-1 : ℂ) • ba) := by
    simp only [Ψm, neg_one_smul, sub_eq_add_neg]
  have h1 : star (1 : ℂ) = 1 := star_one ℂ
  have hn1 : star (-1 : ℂ) = -1 := by simp
  have hEp : star Ψp ⬝ᵥ (H *ᵥ Ψp) = εa + εb + J + K := by
    rw [hp, combination_element H ab ba h1, hE₁, hE₂, hE₃, hE₄]; ring
  have hEm : star Ψm ⬝ᵥ (H *ᵥ Ψm) = εa + εb + J - K := by
    rw [hm, combination_element H ab ba hn1, hE₁, hE₂, hE₃, hE₄]; ring
  have hEpm : star Ψp ⬝ᵥ (H *ᵥ Ψm) = 0 := by
    rw [hp, hm, combination_element H ab ba h1, hE₁, hE₂, hE₃, hE₄]; ring
  have hNp : star Ψp ⬝ᵥ Ψp = 1 := by
    have h0 := combination_element (1 : Matrix (ι × ι) (ι × ι) ℂ) ab ba h1 1
    rw [← hp] at h0
    simp only [Matrix.one_mulVec, hG₁, hG₂, hG₃, hG₄] at h0
    rw [h0]; norm_num
  have hNm : star Ψm ⬝ᵥ Ψm = 1 := by
    have h0 := combination_element (1 : Matrix (ι × ι) (ι × ι) ℂ) ab ba hn1 (-1)
    rw [← hm] at h0
    simp only [Matrix.one_mulVec, hG₁, hG₂, hG₃, hG₄] at h0
    rw [h0]; norm_num
  have hNorm (x : ι × ι → ℂ) (hx : star x ⬝ᵥ x = 1) : ‖WithLp.toLp 2 x‖ = 1 := by
    have h0 : ((‖WithLp.toLp 2 x‖ : ℝ) : ℂ) ^ 2 = 1 := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 x)
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hx] at h1
      exact h1.symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h0)
  have hSwapP (i j : ι) : Ψp (j, i) = Ψp (i, j) := by
    simp only [Ψp, ab, ba, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hSwapM (i j : ι) : Ψm (j, i) = -Ψm (i, j) := by
    simp only [Ψm, ab, ba, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  refine ⟨⟨hJr, hKr, hNorm Ψp hNp, hNorm Ψm hNm, funext fun p => ?_, funext fun p => ?_, hEpm⟩,
    ⟨hEp, hEm⟩, ?_, ?_⟩
  · rw [hP]; exact hSwapP _ _
  · rw [hP]; exact hSwapM _ _
  · intro v hv
    constructor
    · change star ab ⬝ᵥ (V *ᵥ ab) = _
      rw [hv]
      simp only [ab, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type, Pi.star_apply,
        star_mul']
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      simp only [Complex.star_def]
      ring
    · change star ba ⬝ᵥ (V *ᵥ ab) = _
      rw [hv]
      simp only [ab, ba, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type,
        Pi.star_apply, star_mul', star_star]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- The spin part: the projections on `Sym` and `Anti` are `(1 ± S) / 2` with the spin swap `S`.
  let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 : Matrix _ _ ℂ).submatrix Prod.swap id
  let Ps : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℂ) • (1 + S)
  let Pa : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℂ) • (1 - S)
  have hS (χ : Fin 2 × Fin 2 → ℂ) : S *ᵥ χ = fun s => χ s.swap := by
    ext s
    simp [S, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.one_apply]
  have hσσ : (1 / 2 : ℂ) • (1 + σσ) = S :=
    (spin_exchange_identity 0 S fun u v => by
      rw [hS]; exact funext fun p => mul_comm _ _).1.1.symm
  have hSS : S * S = 1 := by
    refine Matrix.ext_of_mulVec_single fun s => ?_
    rw [← Matrix.mulVec_mulVec, hS, hS, Matrix.one_mulVec]
    simp
  have hSH : Sᴴ = S := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [S, Matrix.one_apply]
  have hPaa : Paᴴ * Pa = Pa := by
    simp only [Pa, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hSH, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub, hSS, Matrix.one_mul, Matrix.mul_one]
    simp only [star_div₀, star_one, star_ofNat]
    module
  have hPss : Psᴴ * Ps = Ps := by
    simp only [Ps, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hSH, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, hSS, Matrix.one_mul, Matrix.mul_one]
    simp only [star_div₀, star_one, star_ofNat]
    module
  have hPas : Paᴴ * Ps = 0 := by
    simp only [Pa, Ps, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hSH, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_add, hSS, Matrix.one_mul, Matrix.mul_one]
    module
  have hPsa : Psᴴ * Pa = 0 := by
    simp only [Pa, Ps, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hSH, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_sub, hSS, Matrix.one_mul, Matrix.mul_one]
    module
  have hPsum : Pa + Ps = 1 := by simp only [Pa, Ps]; module
  have hPaV (χ : Fin 2 × Fin 2 → ℂ) (s : Fin 2 × Fin 2) :
      (Pa *ᵥ χ) s = (χ s - χ s.swap) / 2 := by
    simp only [Pa, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hS, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hPsV (χ : Fin 2 × Fin 2 → ℂ) (s : Fin 2 × Fin 2) :
      (Ps *ᵥ χ) s = (χ s + χ s.swap) / 2 := by
    simp only [Ps, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hS, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  have hPaMem (χ : Fin 2 × Fin 2 → ℂ) : Pa *ᵥ χ ∈ Anti := by
    refine Submodule.mem_span_singleton.mpr ⟨(χ (0, 1) - χ (1, 0)) / 2, ?_⟩
    ext ⟨i, j⟩
    rw [hPaV]
    fin_cases i <;> fin_cases j <;> simp [tp, up, dn]
    ring
  have hPsMem (χ : Fin 2 × Fin 2 → ℂ) : Ps *ᵥ χ ∈ Sym := by
    refine Submodule.mem_span_triple.mpr
      ⟨χ (0, 0), χ (1, 1), (χ (0, 1) + χ (1, 0)) / 2, ?_⟩
    ext ⟨i, j⟩
    rw [hPsV]
    fin_cases i <;> fin_cases j <;> simp [tp, up, dn]
    ring
  have hAntiSwap (χ : Fin 2 × Fin 2 → ℂ) (hχ : χ ∈ Anti) (s : Fin 2 × Fin 2) :
      χ s.swap = -χ s := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hχ
    obtain ⟨i, j⟩ := s
    simp only [tp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.swap_prod_mk]; ring
  have hSymSwap (χ : Fin 2 × Fin 2 → ℂ) (hχ : χ ∈ Sym) (s : Fin 2 × Fin 2) :
      χ s.swap = χ s := by
    obtain ⟨c₁, c₂, c₃, rfl⟩ := Submodule.mem_span_triple.mp hχ
    obtain ⟨i, j⟩ := s
    simp only [tp, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Prod.swap_prod_mk]; ring
  let T : Matrix ((ι × ι) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ := emb Ψp Pa + emb Ψm Ps
  have hT (χ : Fin 2 × Fin 2 → ℂ) :
      T *ᵥ χ = tensor Ψp (Pa *ᵥ χ) + tensor Ψm (Ps *ᵥ χ) := by
    simp only [T, Matrix.add_mulVec, emb_mulVec]
    rfl
  have hTAnti (χ : Fin 2 × Fin 2 → ℂ) (hχ : χ ∈ Anti) : T *ᵥ χ = tensor Ψp χ := by
    rw [hT]
    ext p
    simp only [tensor, Pi.add_apply, hPaV, hPsV, hAntiSwap χ hχ]
    ring
  have hTSym (χ : Fin 2 × Fin 2 → ℂ) (hχ : χ ∈ Sym) : T *ᵥ χ = tensor Ψm χ := by
    rw [hT]
    ext p
    simp only [tensor, Pi.add_apply, hPaV, hPsV, hSymSwap χ hχ]
    ring
  have hTT : Tᴴ * T = 1 := by
    simp only [T, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      conjTranspose_emb_mul_emb, hPaa, hPss, hPas, hPsa, hNp, hNm, one_smul, smul_zero, add_zero,
      zero_add]
    exact hPsum
  have hRange : LinearMap.range T.mulVecLin = W := by
    apply le_antisymm
    · rintro _ ⟨χ, rfl⟩
      rw [Matrix.mulVecLin_apply, hT]
      exact W.add_mem (Submodule.subset_span (Or.inl ⟨_, hPaMem χ, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨_, hPsMem χ, rfl⟩))
    · refine Submodule.span_le.mpr ?_
      rintro _ (⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩)
      · exact ⟨χ, hTAnti χ hχ⟩
      · exact ⟨χ, hTSym χ hχ⟩
  have hInj : Function.Injective T.mulVecLin := by
    intro x y hxy
    have h0 := congrArg (fun z => Tᴴ *ᵥ z) hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTT] using h0
  refine ⟨?_, ?_, T, hTAnti, hTSym, hTT, hRange, ?_⟩
  · rw [← hRange, LinearMap.finrank_range_of_inj hInj]
    simp
  · intro w hw p s
    rw [← hRange] at hw
    obtain ⟨χ, rfl⟩ := hw
    obtain ⟨i, j⟩ := p
    rw [Matrix.mulVecLin_apply, hT]
    simp only [tensor, Pi.add_apply, Prod.swap_prod_mk, hSwapP i j, hSwapM i j,
      hAntiSwap _ (hPaMem χ), hSymSwap _ (hPsMem χ)]
    ring
  · rw [Matrix.mul_assoc]
    simp only [T, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, kronecker_one_mul_emb,
      conjTranspose_emb_mul_emb, hPaa, hPss, hPas, hPsa, hEp, hEm, smul_zero, add_zero, zero_add]
    have hσσ' : (K / 2) • (1 + σσ) = K • S := by
      rw [← hσσ, smul_smul]
      congr 1
      ring
    rw [hσσ']
    simp only [Pa, Ps]
    module

end MathlibExt.Physics
