/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.StabilizerCode
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The Pauli group, its binary representation, and stabilizer tableaux

Basis states of `n` qubits are indexed by `F₂ⁿ = Fin n → ZMod 2`, and
`Cslib.CodingTheory.CSS.pauli x z` is the operator `X^x Z^z`, which sends `|v⟩` to
`(-1)^(z · v) |v + x⟩`. Every element of the `n`-qubit Pauli group is `i^k X^x Z^z` for exactly
one `(k, x, z) ∈ ZMod 4 × F₂ⁿ × F₂ⁿ`; on one qubit, `Y = i X Z` is `(1, 1, 1)`.

* `PauliGroup n` records an element by these coordinates. Its product is
  `(i^k X^x Z^z) (i^k' X^x' Z^z') = i^(k + k' + 2 (z · x')) X^(x + x') Z^(z + z')`, and
  `PauliGroup.toMatrix` is an injective multiplicative map into the unitary group. The group has
  `4 ^ (n + 1)` elements; each squares to `1` or `-1` and is Hermitian exactly when it squares
  to `1`.
* Forgetting the phase sends products to sums of the binary vectors `(x, z) ∈ F₂ⁿ × F₂ⁿ`
  (`PauliGroup.vec_mul`). Two elements commute exactly when the symplectic form
  `ω((x, z), (x', z')) = x · z' + x' · z` of their binary vectors vanishes
  (`PauliGroup.commute_iff`; `PauliGroup.commute_toMatrix_iff` for their matrices), and
  anticommute otherwise (`PauliGroup.toMatrix_mul_toMatrix`). The form is bilinear, alternating
  and nondegenerate.
* A `StabilizerTableau n` has `n` rows in `PauliGroup n`. Its semantics
  `StabilizerTableau.stateSpace` is the joint `+1` eigenspace of the rows, which is the code
  space `Cslib.CodingTheory.StabilizerCode.codeSpace` of the same generators. If the rows square
  to `1`, have pairwise vanishing symplectic form, and have linearly independent binary vectors,
  the eigenspace is a line; de Wolf calls its unit vectors (equal up to a global phase) the
  stabilizer state of the tableau. The basis state `|x⟩` has the rows `(-1)^(x_j) Z_j`; for
  `x = 0` they are `Z_0, …, Z_{n-1}` (rows and qubits are indexed from `0`).

Rows carry the fourth-root phases `i ^ k` of the Pauli group; for a row that squares to `1` the
phase is `±1` when `x · z = 0` and `±i` when `x · z = 1`.

## Sources

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Chapter 20, Section 20.1:
  the Pauli group `{±1, ±i} · {I, X, Y, Z}^⊗n` with `4 ^ (n + 1)` elements and `Y = i X Z`; a
  state determined by `n` independent stabilizing Pauli elements is a stabilizer state, and every
  basis state is one (`|0⟩` is stabilized by `Z`, `|1⟩` by `-Z`).
* D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute
  of Technology (1997), arXiv:quant-ph/9705052. Section 3.2: the space fixed by an abelian
  stabilizer containing neither `i` nor `-1`; every Pauli element squares to `±1`, is unitary,
  and is Hermitian or anti-Hermitian, and any two commute or anticommute. Section 3.4: in the binary
  representation products become sums, and two elements commute exactly when the form of
  equation (3.23) vanishes.
-/

@[expose] public section

open scoped Matrix

namespace Cslib.CodingTheory

open Cslib.CodingTheory.CSS

/-- **The `n`-qubit Pauli group in binary coordinates.** The element `⟨k, x, z⟩` stands for the
operator `i ^ k X^x Z^z` (`PauliGroup.toMatrix`): phase flips `Z` on the qubits where `z` is `1`,
then bit flips `X` on the qubits where `x` is `1`, times the scalar `i ^ k`. -/
@[ext]
structure PauliGroup (n : ℕ) where
  /-- The phase exponent `k`: the element carries the scalar `i ^ k`. -/
  phase : ZMod 4
  /-- The bit-flip part: `X` acts on the qubits where `x` is `1`. -/
  x : Fin n → ZMod 2
  /-- The phase-flip part: `Z` acts on the qubits where `z` is `1`. -/
  z : Fin n → ZMod 2
  deriving DecidableEq

namespace PauliGroup

/-- **Identity.** The element `⟨0, 0, 0⟩`, the operator `I`. -/
instance {n : ℕ} : One (PauliGroup n) :=
  ⟨⟨0, 0, 0⟩⟩

/-- **Product.** `⟨k, x, z⟩ * ⟨k', x', z'⟩ = ⟨k + k' + 2 (z · x'), x + x', z + z'⟩`: moving `Z^z`
past `X^x'` costs the sign `(-1)^(z · x')`, so the bit `z · x'` enters the phase as
`2 * (z · x').val` in `ZMod 4`. -/
instance {n : ℕ} : Mul (PauliGroup n) :=
  ⟨fun P Q => ⟨P.phase + Q.phase + 2 * ((P.z ⬝ᵥ Q.x).val : ZMod 4), P.x + Q.x, P.z + Q.z⟩⟩

/-- **Inverse.** `⟨k, x, z⟩⁻¹ = ⟨-k + 2 (x · z), x, z⟩`, since `Z^z X^x = (-1)^(x · z) X^x Z^z`. -/
instance {n : ℕ} : Inv (PauliGroup n) :=
  ⟨fun P => ⟨-P.phase + 2 * ((P.x ⬝ᵥ P.z).val : ZMod 4), P.x, P.z⟩⟩

private theorem mul_phase {n : ℕ} (P Q : PauliGroup n) :
    (P * Q).phase = P.phase + Q.phase + 2 * ((P.z ⬝ᵥ Q.x).val : ZMod 4) := rfl

private theorem mul_x {n : ℕ} (P Q : PauliGroup n) : (P * Q).x = P.x + Q.x := rfl

private theorem mul_z {n : ℕ} (P Q : PauliGroup n) : (P * Q).z = P.z + Q.z := rfl

private theorem inv_phase {n : ℕ} (P : PauliGroup n) :
    P⁻¹.phase = -P.phase + 2 * ((P.x ⬝ᵥ P.z).val : ZMod 4) := rfl

private theorem inv_x {n : ℕ} (P : PauliGroup n) : P⁻¹.x = P.x := rfl

private theorem inv_z {n : ℕ} (P : PauliGroup n) : P⁻¹.z = P.z := rfl

private theorem one_phase {n : ℕ} : (1 : PauliGroup n).phase = 0 := rfl

private theorem one_x {n : ℕ} : (1 : PauliGroup n).x = 0 := rfl

private theorem one_z {n : ℕ} : (1 : PauliGroup n).z = 0 := rfl

private theorem two_val_add : ∀ a b : ZMod 2,
    2 * ((a + b).val : ZMod 4) = 2 * (a.val : ZMod 4) + 2 * (b.val : ZMod 4) := by
  decide

/-- The product of `PauliGroup n` is associative. -/
protected theorem mul_assoc {n : ℕ} (P Q R : PauliGroup n) : P * Q * R = P * (Q * R) := by
  refine PauliGroup.ext ?_ (add_assoc _ _ _) (add_assoc _ _ _)
  simp only [mul_phase, mul_x, mul_z, add_dotProduct, dotProduct_add, two_val_add]
  ring

/-- The identity `⟨0, 0, 0⟩` is a left identity for the product. -/
protected theorem one_mul {n : ℕ} (P : PauliGroup n) : 1 * P = P := by
  refine PauliGroup.ext ?_ (zero_add _) (zero_add _)
  simp [mul_phase, one_phase, one_z]

/-- The inverse `⟨-k + 2 (x · z), x, z⟩` is a left inverse of `⟨k, x, z⟩`. -/
protected theorem inv_mul_cancel {n : ℕ} (P : PauliGroup n) : P⁻¹ * P = 1 := by
  refine PauliGroup.ext ?_ (CSS.add_self_eq_zero _) (CSS.add_self_eq_zero _)
  rw [mul_phase, inv_phase, inv_z, one_phase, dotProduct_comm P.z P.x]
  exact (by decide : ∀ k : ZMod 4, ∀ a : ZMod 2,
    -k + 2 * (a.val : ZMod 4) + k + 2 * (a.val : ZMod 4) = 0) _ _

/-- **The Pauli group law.** The product, identity and inverse above, assembled by
`Group.ofLeftAxioms` from `PauliGroup.mul_assoc`, `PauliGroup.one_mul` and
`PauliGroup.inv_mul_cancel`. -/
instance {n : ℕ} : Group (PauliGroup n) :=
  Group.ofLeftAxioms PauliGroup.mul_assoc PauliGroup.one_mul PauliGroup.inv_mul_cancel

/-- **Finiteness.** `PauliGroup n` is in bijection with `ZMod 4 × F₂ⁿ × F₂ⁿ`. -/
instance {n : ℕ} : Fintype (PauliGroup n) :=
  Fintype.ofEquiv (ZMod 4 × (Fin n → ZMod 2) × (Fin n → ZMod 2))
    ⟨fun t => ⟨t.1, t.2.1, t.2.2⟩, fun P => (P.phase, P.x, P.z), fun _ => rfl, fun _ => rfl⟩

/-- **Order of the Pauli group.** With the `Fintype` instance above, `PauliGroup n` has
`4 ^ (n + 1)` elements. -/
theorem card_eq_four_pow {n : ℕ} : Fintype.card (PauliGroup n) = 4 ^ (n + 1) := by
  refine (Fintype.ofEquiv_card _).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi_const, ZMod.card, ZMod.card, pow_succ',
    ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **Matrix of an element.** `toMatrix ⟨k, x, z⟩ = i ^ k • X^x Z^z`, where `X^x Z^z` is
`Cslib.CodingTheory.CSS.pauli x z`, sending `|v⟩` to `(-1)^(z · v) |v + x⟩`, and `i ^ k` is
`Complex.I ^ k.val`. -/
noncomputable def toMatrix {n : ℕ} (P : PauliGroup n) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Complex.I ^ P.phase.val • pauli P.x P.z

private theorem pauli_zero_zero {n : ℕ} :
    CSS.pauli (0 : Fin n → ZMod 2) 0 = 1 := by
  ext u v
  simp [CSS.pauli, Matrix.one_apply, CSS.sign_zero]

/-- `toMatrix` sends the identity `⟨0, 0, 0⟩` to the identity matrix. -/
theorem toMatrix_one {n : ℕ} : toMatrix (1 : PauliGroup n) = 1 := by
  simp [toMatrix, one_phase, one_x, one_z, pauli_zero_zero]

private theorem I_pow_val_add {k k' : ZMod 4} :
    Complex.I ^ (k + k').val = Complex.I ^ k.val * Complex.I ^ k'.val := by
  rw [ZMod.val_add, ← Complex.I_pow_eq_pow_mod, pow_add]

private theorem I_pow_two_val {b : ZMod 2} :
    Complex.I ^ (2 * (b.val : ZMod 4)).val = CSS.sign b := by
  rw [(by decide : ∀ a : ZMod 2, (2 * (a.val : ZMod 4)).val = 2 * a.val) b, pow_mul, Complex.I_sq,
    CSS.sign]

private theorem pauli_mul {n : ℕ} (a b a' b' : Fin n → ZMod 2) :
    CSS.pauli a b * CSS.pauli a' b'
      = CSS.sign (b ⬝ᵥ a') • CSS.pauli (a + a') (b + b') := by
  rw [StabilizerCode.pauli_eq_pauliXZ, StabilizerCode.pauli_eq_pauliXZ,
    StabilizerCode.pauli_eq_pauliXZ, MathlibExt.Quantum.PauliXZ.pauliXZ_mul]
  simp only [CSS.sign]

/-- **`toMatrix` is multiplicative.** `toMatrix (P * Q) = toMatrix P * toMatrix Q` for all
`P Q : PauliGroup n`. -/
theorem toMatrix_mul {n : ℕ} (P Q : PauliGroup n) :
    toMatrix (P * Q) = toMatrix P * toMatrix Q := by
  simp only [toMatrix, mul_phase, mul_x, mul_z, I_pow_val_add, I_pow_two_val,
    smul_mul_smul_comm, pauli_mul, smul_smul]

private theorem toMatrix_apply {n : ℕ} (P : PauliGroup n) (u v : Fin n → ZMod 2) :
    toMatrix P u v
      = Complex.I ^ P.phase.val * (if u = v + P.x then CSS.sign (P.z ⬝ᵥ v) else 0) := by
  simp only [toMatrix, Matrix.smul_apply, CSS.pauli, Matrix.of_apply, smul_eq_mul]

/-- The entry of `toMatrix P` in row `P.x` and column `0` is `i ^ P.phase.val`. -/
private theorem toMatrix_apply_x_zero {n : ℕ} (P : PauliGroup n) :
    toMatrix P P.x 0 = Complex.I ^ P.phase.val := by
  rw [toMatrix_apply, ite_eq_left (zero_add P.x).symm, dotProduct_zero, CSS.sign_zero, mul_one]

private theorem sign_injective : Function.Injective CSS.sign := by
  intro a b h
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    first
      | rfl
      | norm_num [CSS.sign_zero, CSS.sign_one] at h

private theorem I_pow_val_injective {k k' : ZMod 4}
    (h : Complex.I ^ k.val = Complex.I ^ k'.val) : k = k' := by
  apply ZMod.val_injective 4
  have hk := ZMod.val_lt k
  have hk' := ZMod.val_lt k'
  interval_cases k.val <;> interval_cases k'.val <;>
    first
      | rfl
      | norm_num [Complex.ext_iff, Complex.I_pow_three] at h

/-- **The representation is faithful.** `toMatrix` is injective, so each operator
`i ^ k X^x Z^z` determines `(k, x, z)`. -/
theorem toMatrix_injective {n : ℕ} : Function.Injective (toMatrix (n := n)) := by
  intro P Q h
  have h0 : Complex.I ^ P.phase.val = toMatrix Q P.x 0 := by
    rw [← toMatrix_apply_x_zero, h]
  have hPx : P.x = Q.x := by
    by_contra hxx
    rw [toMatrix_apply, zero_add, ite_eq_right hxx, mul_zero] at h0
    exact pow_ne_zero _ Complex.I_ne_zero h0
  have hPk : P.phase = Q.phase := by
    rw [hPx, toMatrix_apply_x_zero] at h0
    exact I_pow_val_injective h0
  refine PauliGroup.ext hPk hPx (funext fun i => ?_)
  have h1 := congrFun (congrFun h (Pi.single i 1 + P.x)) (Pi.single i 1)
  simp only [toMatrix_apply, ← hPx, ← hPk, ite_true] at h1
  simpa using sign_injective (mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) h1)

private theorem conjTranspose_pauli {n : ℕ} (a b : Fin n → ZMod 2) :
    (CSS.pauli a b)ᴴ = CSS.sign (a ⬝ᵥ b) • CSS.pauli a b := by
  have h := QuantumCode.conjTranspose_pauli_mul_pauli a b 0 0
  rwa [pauli_zero_zero, mul_one, add_zero, add_zero, dotProduct_comm b a] at h

private theorem star_I_pow_val {k : ZMod 4} :
    star (Complex.I ^ k.val) = Complex.I ^ (-k).val := by
  have hinv : Complex.I ^ (-k).val * Complex.I ^ k.val = 1 := by
    rw [← I_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  rw [eq_inv_of_mul_eq_one_left hinv, ← inv_pow, Complex.inv_I, star_pow, Complex.star_def,
    Complex.conj_I]

/-- **Adjoint.** `(toMatrix P)ᴴ = toMatrix P⁻¹` for every `P : PauliGroup n`. -/
theorem conjTranspose_toMatrix {n : ℕ} (P : PauliGroup n) : (toMatrix P)ᴴ = toMatrix P⁻¹ := by
  simp only [toMatrix, Matrix.conjTranspose_smul, conjTranspose_pauli, inv_phase, inv_x, inv_z,
    smul_smul, I_pow_val_add, star_I_pow_val, I_pow_two_val]

/-- **Unitarity.** For every `P : PauliGroup n`, `toMatrix P` lies in
`Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`. -/
theorem toMatrix_mem_unitaryGroup {n : ℕ} (P : PauliGroup n) :
    toMatrix P ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_toMatrix,
    ← toMatrix_mul, mul_inv_cancel, toMatrix_one]

/-- **Squares.** For every `P : PauliGroup n`, `toMatrix P * toMatrix P` is `1` or `-1`. -/
theorem toMatrix_mul_self {n : ℕ} (P : PauliGroup n) :
    toMatrix P * toMatrix P = 1 ∨ toMatrix P * toMatrix P = -1 := by
  have hval : ∀ k : ZMod 4, ∀ b : ZMod 2, (k + k + 2 * (b.val : ZMod 4)).val = 0 ∨
      (k + k + 2 * (b.val : ZMod 4)).val = 2 := by
    decide
  rw [← toMatrix_mul]
  simp only [toMatrix, mul_phase, mul_x, mul_z, CSS.add_self_eq_zero, pauli_zero_zero]
  rcases hval P.phase (P.z ⬝ᵥ P.x) with h | h <;> rw [h] <;> simp

/-- **Hermitian elements.** For `P : PauliGroup n`, `toMatrix P` is Hermitian exactly when
`P * P = 1`. -/
theorem isHermitian_toMatrix_iff {n : ℕ} (P : PauliGroup n) :
    (toMatrix P).IsHermitian ↔ P * P = 1 := by
  rw [Matrix.IsHermitian, conjTranspose_toMatrix, toMatrix_injective.eq_iff, inv_eq_iff_mul_eq_one]

/-- **Binary vector.** The pair `(x, z) ∈ F₂ⁿ × F₂ⁿ` of `⟨k, x, z⟩`; the phase is forgotten. -/
def vec {n : ℕ} (P : PauliGroup n) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (P.x, P.z)

/-- **Products become sums.** `(P * Q).vec = P.vec + Q.vec` for all `P Q : PauliGroup n`. -/
theorem vec_mul {n : ℕ} (P Q : PauliGroup n) : (P * Q).vec = P.vec + Q.vec := by
  rfl

/-- **Symplectic form.** The bilinear form `ω((x, z), (x', z')) = x · z' + x' · z` over `ZMod 2`
on `F₂ⁿ × F₂ⁿ`, built from `dotProductBilin`. -/
noncomputable def symplecticForm (n : ℕ) :
    LinearMap.BilinForm (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  ((dotProductBilin (ZMod 2) (ZMod 2)).compl₁₂ (LinearMap.fst (ZMod 2) _ _)
      (LinearMap.snd (ZMod 2) _ _)) +
    ((dotProductBilin (ZMod 2) (ZMod 2)).compl₁₂ (LinearMap.fst (ZMod 2) _ _)
      (LinearMap.snd (ZMod 2) _ _)).flip

/-- **Value of the symplectic form.** `symplecticForm n v w = v.1 · w.2 + w.1 · v.2`. -/
theorem symplecticForm_apply {n : ℕ} (v w : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticForm n v w = v.1 ⬝ᵥ w.2 + w.1 ⬝ᵥ v.2 := by
  simp [symplecticForm]

/-- **The form is alternating.** `symplecticForm n v v = 0` for every `v`. -/
theorem isAlt_symplecticForm {n : ℕ} : (symplecticForm n).IsAlt := by
  intro v
  rw [symplecticForm_apply]
  exact CharTwo.add_self_eq_zero _

/-- **The form is nondegenerate.** If `symplecticForm n v w = 0` for all `w` then `v = 0`, and the
same in the second argument. -/
theorem nondegenerate_symplecticForm {n : ℕ} : (symplecticForm n).Nondegenerate := by
  have hleft : (symplecticForm n).SeparatingLeft := fun v h => Prod.ext
    (funext fun i => by simpa [symplecticForm_apply] using h (0, Pi.single i 1))
    (funext fun i => by simpa [symplecticForm_apply] using h (Pi.single i 1, 0))
  refine ⟨hleft, fun w h => hleft w fun v => ?_⟩
  rw [symplecticForm_apply, add_comm, ← symplecticForm_apply, h v]

/-- **Commutation rule.** For `P Q : PauliGroup n`,
`toMatrix P * toMatrix Q = sign ω • (toMatrix Q * toMatrix P)` with
`ω = symplecticForm n P.vec Q.vec` and `sign ω = (-1) ^ ω.val`
(`Cslib.CodingTheory.CSS.sign`): the operators commute when `ω = 0` and anticommute when
`ω = 1`. -/
theorem toMatrix_mul_toMatrix {n : ℕ} (P Q : PauliGroup n) :
    toMatrix P * toMatrix Q =
      sign (symplecticForm n P.vec Q.vec) • (toMatrix Q * toMatrix P) := by
  simp only [toMatrix, smul_mul_smul_comm, pauli_mul, smul_smul, symplecticForm_apply, vec,
    CSS.sign_add, add_comm Q.x P.x, add_comm Q.z P.z, dotProduct_comm P.z, dotProduct_comm Q.z]
  congr 1
  linear_combination -(Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val * sign (Q.x ⬝ᵥ P.z)) *
    CSS.sign_mul_self (P.x ⬝ᵥ Q.z)

/-- **Commuting operators.** For `P Q : PauliGroup n`, `toMatrix P` and `toMatrix Q` commute
exactly when `symplecticForm n P.vec Q.vec = 0`. -/
theorem commute_toMatrix_iff {n : ℕ} (P Q : PauliGroup n) :
    Commute (toMatrix P) (toMatrix Q) ↔ symplecticForm n P.vec Q.vec = 0 := by
  rw [commute_iff_eq, toMatrix_mul_toMatrix, ← toMatrix_mul]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (symplecticForm n P.vec Q.vec) with h | h
  · simp [h, CSS.sign_zero]
  · simp only [h, CSS.sign_one, one_ne_zero, iff_false]
    intro h0
    have h1 := congrFun (congrFun h0 (Q * P).x) 0
    simp [toMatrix_apply_x_zero, neg_eq_iff_add_eq_zero] at h1

/-- **Commuting elements.** `P` and `Q` commute in the group `PauliGroup n` exactly when
`symplecticForm n P.vec Q.vec = 0`. -/
theorem commute_iff {n : ℕ} (P Q : PauliGroup n) :
    Commute P Q ↔ symplecticForm n P.vec Q.vec = 0 := by
  simp only [← commute_toMatrix_iff, commute_iff_eq, ← toMatrix_mul, toMatrix_injective.eq_iff]

end PauliGroup

/-- **Stabilizer tableau** on `n` qubits: `n` rows in `PauliGroup n`, the generators. Row `j`
holds the binary vector `(x_j, z_j)` and the phase `k_j` of the generator `i ^ k_j X^x_j Z^z_j`. -/
structure StabilizerTableau (n : ℕ) where
  /-- Row `j`: the generator `i ^ k_j X^x_j Z^z_j`. -/
  row : Fin n → PauliGroup n

namespace StabilizerTableau

/-- **Semantics of a tableau.** The joint `+1` eigenspace of the rows, as the code space
`Cslib.CodingTheory.StabilizerCode.codeSpace` of the generators `i ^ k_j • X^x_j Z^z_j`. -/
noncomputable def stateSpace {n : ℕ} (T : StabilizerTableau n) :
    Submodule ℂ ((Fin n → ZMod 2) → ℂ) :=
  StabilizerCode.codeSpace (fun j => (T.row j).x) (fun j => (T.row j).z)
    (fun j => Complex.I ^ (T.row j).phase.val)

/-- **Joint `+1` eigenspace.** For a tableau `T` and `v : F₂ⁿ → ℂ`, `v ∈ T.stateSpace` exactly
when `(T.row j).toMatrix *ᵥ v = v` for every row `j`. -/
theorem mem_stateSpace_iff {n : ℕ} (T : StabilizerTableau n) (v : (Fin n → ZMod 2) → ℂ) :
    v ∈ T.stateSpace ↔ ∀ j, (T.row j).toMatrix *ᵥ v = v := by
  simp only [stateSpace, StabilizerCode.codeSpace, StabilizerCode.generator,
    PauliGroup.toMatrix, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero]

/-- **A stabilizer tableau determines one state.** Let `T` be a tableau whose rows square to `1`
(`hsq`), whose binary vectors have pairwise symplectic form `0` (`hcomm`), and whose binary vectors
are linearly independent over `ZMod 2` (`hind`). Then the joint `+1` eigenspace of the rows has
dimension `1`; de Wolf calls its unit vectors (equal up to a global phase) the stabilizer state
of `T`. -/
theorem finrank_stateSpace {n : ℕ} (T : StabilizerTableau n) (hsq : ∀ j, T.row j * T.row j = 1)
    (hcomm : ∀ j k, PauliGroup.symplecticForm n (T.row j).vec (T.row k).vec = 0)
    (hind : LinearIndependent (ZMod 2) fun j => (T.row j).vec) :
    Module.finrank ℂ T.stateSpace = 1 := by
  have hsqM : ∀ j, (T.row j).toMatrix * (T.row j).toMatrix = 1 := fun j => by
    rw [← PauliGroup.toMatrix_mul, hsq j, PauliGroup.toMatrix_one]
  exact (StabilizerCode.finrank_stabilizerCode _ _ _ hsqM
    (fun j k => (PauliGroup.commute_toMatrix_iff _ _).mpr (hcomm j k)) hind).trans (by simp)

/-- **Tableau of a computational basis state.** For `x : F₂ⁿ`, row `j` is `(-1)^(x_j) Z_j`: the
element `⟨2 * (x j).val, 0, Pi.single j 1⟩`. -/
def ofBitString {n : ℕ} (x : Fin n → ZMod 2) : StabilizerTableau n :=
  ⟨fun j => ⟨2 * ((x j).val : ZMod 4), 0, Pi.single j 1⟩⟩

private theorem toMatrix_ofBitString_apply {n : ℕ} (x : Fin n → ZMod 2)
    (j : Fin n) (v : (Fin n → ZMod 2) → ℂ) (u : Fin n → ZMod 2) :
    (((ofBitString x).row j).toMatrix *ᵥ v) u
      = CSS.sign (x j + u j) * v u := by
  simp only [ofBitString, PauliGroup.toMatrix, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    CSS.pauli_mulVec_apply, add_zero, single_dotProduct, one_mul, PauliGroup.I_pow_two_val,
    CSS.sign_add, mul_assoc]

/-- **The state of `ofBitString x`.** For `x : F₂ⁿ`, the joint `+1` eigenspace of the rows
`(-1)^(x_j) Z_j` is the line through the basis vector `|x⟩ = Pi.single x 1`. -/
theorem stateSpace_ofBitString {n : ℕ} (x : Fin n → ZMod 2) :
    (ofBitString x).stateSpace = ℂ ∙ (Pi.single x 1 : (Fin n → ZMod 2) → ℂ) := by
  ext v
  simp only [mem_stateSpace_iff, Submodule.mem_span_singleton, funext_iff,
    toMatrix_ofBitString_apply]
  constructor
  · intro h
    refine ⟨v x, fun u => ?_⟩
    by_cases hux : u = x
    · simp [hux]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hux
      have h1 := h j u
      rw [(by decide : ∀ a b : ZMod 2, a ≠ b → b + a = 1) _ _ hj, CSS.sign_one, neg_one_mul] at h1
      simp [hux, self_eq_neg.mp h1.symm]
  · rintro ⟨a, ha⟩ j u
    rw [← ha]
    by_cases hux : u = x
    · simp [hux, CharTwo.add_self_eq_zero, CSS.sign_zero]
    · simp [hux]

/-- **The tableau of `|0…0⟩` is `Z_0, …, Z_{n-1}`** (rows and qubits indexed from `0`). Row `j`
of `ofBitString 0` is `⟨0, 0, Pi.single j 1⟩`, the operator `Z_j`. -/
theorem ofBitString_zero_row {n : ℕ} (j : Fin n) :
    (ofBitString (0 : Fin n → ZMod 2)).row j = ⟨0, 0, Pi.single j 1⟩ := by
  simp [ofBitString]

end StabilizerTableau

end Cslib.CodingTheory
