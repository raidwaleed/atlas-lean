/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TernaryArithmetic
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TernaryStages
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# From vectors of norms 1, 2 and either 3 or 5 to a ternary step

For each possible triple of integer pairings, either the vector given by the formula
`badVector` has negative norm, or the certificate gives an integral map to one of the listed
Gram matrices. The maps need not be surjective. The low six bits are the index; the
remaining nine three-bit fields give the coefficients of the three new generators, each
offset by three.

The escalation is due to M. Bhargava and J. Hanke, *Universal quadratic forms and the
290-Theorem*, preprint (2011).
-/

open Matrix

namespace NumberTheory.QuadraticForms.Internal

/- The third norm to adjoin for a given pairing of vectors of norms one and two. -/
@[expose] public def thirdNorm (b : ℤ) : ℕ := if b = 0 then 5 else 3

/- Polar matrix of the first three generators. -/
@[expose] public def initialMatrix (b u v : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, b, u; b, 4, v; u, v, 2 * (thirdNorm b : ℤ)]

private def blocks : List ℕ := [
  0x0,
  0x45226991934996906dc4d2406000000000000000000000000000000000000000000000000000000000000000000,
  0x44db4d20146d26d089a6d34814d349b42369a491000000000000000000000000000000000000000000000000000,
  0x37227091a26da69091c6d34874db69a42a6db4d21d24da6908dc492206000000000000000000000000000000000,
  0x1a5096d07126d34818db49b42a6db4d20936d26d0a926d348149225b418000000000000000000000000,
  0xdc89420689369a4246db4d21e36da690a9c6d348749b69a423712689180000000000000000,
  0x369a5110234d26d091a6d348191b49b4224db4d2000000000000000000,
  0xdc8d44066d465a41a512719180000000000000000,
  0x0,
  0x0,
  0x134995107146e266092b7133026932910c0000000000000000000000000000000000000000000000000,
  0x34d46da8146d36d3ed24d36954d34db4db8d34da55c8926d3f1c6e2460000000000000000000000000000000000,
  0x34db51311a5136d2b1c69b69e8e34db50a6da6da8536d36d3cd249369569b692420000000000000000000000000,
  0x34d47128146d36d44a469b69e4db4db4ea6da6da7236d36d3b2469b69e71a4db5134e4692800000000000000000,
  0x1a6da8908d28936958db4db4f46da6da8538d36d429c69b69e6924db4ab4db493100000000000000000,
  0x9c6e446072449b4fb8e34da5634d36d36d28d369591b4db4fb4e46da800000000000000000,
  0x36a33110da69c8cc0e44e46606d4664418000000000000000000000000,
  0x0,
  0xda50a64071a65b4234db49905a6996d08da4ca440000000000000000000000000000000000,
  0x34db4a14a28d36d2aa169b6994cb4db4ba69a6da4e38d36d2e9969b69948b4db4ab4d2491480000000000000000,
  0x71a89b4234d44da2228d36d18a269b6904d34db46a6 * 2 ^ 224 +
    0x9a6da2a38d36d1a9a69b6904934db4634d24da21a6926d0800000000,
  0xa33936865134db4aa8da6da4e28d36d2ca369b69a4db4db4c26 * 2 ^ 224 +
    0xda6da5238d36d309b69b69a49b4db4b24da6da4e46d36d2b236d1086,
  0x11385b68051b4db47c4da6da2626d36d1b1b69b6914db4db4726 * 2 ^ 224 +
    0xda6da2e36d36d1c9b69b69149b4db46a4da6da25c6936d1e9345b680,
  0xa36d508651b4db4ac4da6da4e26d36d2d1b69b69a4e34db4c46 * 2 ^ 224 +
    0xda6da5236d36d312369b69a4a34db4b48da6da4e44d36d2b23b93686,
  0x69c49b4234e24da2224d36d191a69b6904e34db46c6 * 2 ^ 224 +
    0x9a6da2a34d36d1b2269b6904a34db4634e44da21c7226d0800000000,
  0x34e25114a22d36d2b1969b6994e34db4bc69a6da4e32d36d2f2169b6994a34db4ab4db521480000000000000000,
  0xda8cc44069c65b4234db51905c7196d08da90c640000000000000000000000000000000000,
  0x0,
  0x26932a10e2adc4cc1246e26604d2652418000000000000000000000000,
  0xd48a28606a289b4fb4d34da5534e36d36e24d369571a4db4fb8e4692800000000000000000,
  0x1c6da5108e25136954db8db4f26dc6da8638e36d431c71b69e69a4db4ab8db493100000000000000000,
  0x38d46da81a6a36d451471b69e8db8db4ea6dc6da7136e36d3a9471b69e49b8db5138e46da800000000000000000,
  0x38db51311a7136d2a9c71b69e4e38db50c6dc6da8636e36d3ce291369571b6a4420000000000000000000000000,
  0x38d471281c7136d3ee28d36958d38db4db4e34da55a9226d3ed44a4860000000000000000000000000000000000,
  0x1b5198906d44e466071a7233036a33210c0000000000000000000000000000000000000000000000000,
  0x0,
  0x0,
  0xd44d28064d265c41b512699180000000000000000,
  0x389b4a10134e26d089a71368149b89b4224dc4da000000000000000000,
  0xd4512a0651369c4226dc4da1d36da710a9471368791b69c422312729180000000000000000,
  0x144a96d06a27136814db89b42a6dc4da0a36e26d0b22713681714a5b418000000000000000000000000,
  0x43226a91946da7109147136878db69c42c6dc4da1e44da7108d4914a06000000000000000000000000000000000,
  0x44dc4da0226e26d091a7136818d389b42389b521000000000000000000000000000000000000000000000000000,
  0x352271919b5197106d48d4806000000000000000000000000000000000000000000000000000000000000000000,
  0x0]

private def coefficients (n : ℕ) (i j : Fin 3) : ℤ :=
  ((n >>> (6 + 9 * i.val + 3 * j.val)) % 8 : ℕ) - (3 : ℤ)

private def badVector (b u v : ℤ) : Fin 3 → ℤ := ![b * v - 4 * u, b * u - 2 * v, 8 - b ^ 2]

private def prod (M : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) : ℤ :=
  Keys.dot x (Receiver.row M y)

private theorem prod_eq (M : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) :
    prod M x y = x ⬝ᵥ M *ᵥ y := by rw [prod, Keys.dot_eq, Receiver.row_fun]

private def checkEntry (a b c : ℕ) : Bool :=
  let p : ℤ := a - (2 : ℤ)
  let u : ℤ := b - (4 : ℤ)
  let v : ℤ := c - (6 : ℤ)
  let A := initialMatrix p u v
  let e := badVector p u v
  let n := (blocks[9 * a + b]?.getD 0 >>> (33 * c)) % 2 ^ 33
  let U := coefficients n
  decide (prod A e e < 0) ||
    match stages[n % 64]? with
    | none => false
    | some S => Receiver.every fun i => Receiver.every fun j =>
      decide (prod A (U i) (U j) = S.T i j)

private theorem all_checked :
    (List.range 5).all (fun a => (List.range 9).all fun b =>
      (List.range 13).all fun c => checkEntry a b c) = true := by
  decide +kernel

/- A nonnegative initial Gram matrix with pairings within the Cauchy bounds contains a stage. -/
public theorem initial_change (p u v : ℤ) (hp : p ^ 2 ≤ 8) (hu : u ^ 2 ≤ 20) (hv : v ^ 2 ≤ 40)
    (hn : ∀ x : Fin 3 → ℤ, 0 ≤ x ⬝ᵥ initialMatrix p u v *ᵥ x) :
    ∃ S ∈ stages, ∃ U : Fin 3 → Fin 3 → ℤ,
      ∀ i j, U i ⬝ᵥ initialMatrix p u v *ᵥ U j = S.T i j := by
  have bp : -2 ≤ p ∧ p ≤ 2 := by constructor <;> nlinarith
  have bu : -4 ≤ u ∧ u ≤ 4 := by constructor <;> nlinarith
  have bv : -6 ≤ v ∧ v ≤ 6 := by constructor <;> nlinarith
  have ha : (p + 2).toNat ∈ List.range 5 := by rw [List.mem_range]; omega
  have hb : (u + 4).toNat ∈ List.range 9 := by rw [List.mem_range]; omega
  have hc : (v + 6).toNat ∈ List.range 13 := by rw [List.mem_range]; omega
  have z := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all_checked _ ha) _ hb) _ hc
  have ep : ((p + 2).toNat : ℤ) - 2 = p := by omega
  have eu : ((u + 4).toNat : ℤ) - 4 = u := by omega
  have ev : ((v + 6).toNat : ℤ) - 6 = v := by omega
  simp only [checkEntry, ep, eu, ev, Bool.or_eq_true, decide_eq_true_eq, prod_eq] at z
  rcases z with h | h
  · exact (not_lt_of_ge (hn _) h).elim
  split at h
  · contradiction
  next s hs =>
    refine ⟨s, List.mem_of_getElem? hs, coefficients ((blocks[9 * (p + 2).toNat +
      (u + 4).toNat]?.getD 0 >>> (33 * (v + 6).toNat)) % 2 ^ 33), ?_⟩
    intro i j
    have he := (Receiver.every_iff _).mp ((Receiver.every_iff _).mp h i) j
    simpa only [decide_eq_true_eq, prod_eq] using he

end NumberTheory.QuadraticForms.Internal
