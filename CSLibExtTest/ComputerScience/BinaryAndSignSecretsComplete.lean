/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.BinaryAndSignSecretsComplete

/-!
# Tests for `CSLibExt.ComputerScience.BinaryAndSignSecretsComplete`

Includes:
- Positive nonzero instantiation of `binaryAndSignSecretsEquivalent` at $q = 3$, $n = 1$, $m = 1$
  with nonzero error law $\chi = \mathrm{pure}(1)$, verifying secret-law transport, coupling at a
  nonzero sample $(A, s, e) = ([[2]], [1], [1])$, exact advantage preservation for a nontrivial
  distinguisher, and polynomial-time witness correctness on $([[2]], [0])$.
- Genuine negative boundary test at $q = 4$, $n = 1$, $m = 1$ (all hypotheses $3 \le q$, $1 \le n$,
  $1 \le m$ hold, violating only `Odd q`): the coupling identity for `binaryToSign` fails at
  $(A, s, e) = ([[1]], [1], [0])$ because $2$ is not a unit in $\mathbb{Z}_4$.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.BinaryAndSignSecretsComplete

open Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open scoped Matrix

/-- Positive nonzero test: at $q = 3$, $n = 1$, $m = 1$ and $\chi = \mathrm{pure}(1)$,
`binaryAndSignSecretsEquivalent` yields the secret-law bijections, uniform invariance, coupling
at $(A, s, e) = ([[2]], [1], [1])$, exact advantage preservation, and uniform polynomial-time
algorithms matching `binarySignSampleData` on $([[2]], [0])$. -/
theorem binaryAndSignSecrets_mod3_positive :
    let u : Fin 1 → ZMod 3 := fun _ => 1
    let σ : (Fin 1 → ZMod 3) → (Fin 1 → ZMod 3) := fun s => (2 : ZMod 3) • s - u
    let μ₀₁ := modularSecrets 3 (binarySecrets 1)
    let μsign := modularSecrets 3 (signSecrets 1)
    let χ : PMF (ZMod 3) := PMF.pure 1
    let A : Matrix (Fin 1) (Fin 1) (ZMod 3) := !![2]
    let s : Fin 1 → ZMod 3 := ![1]
    let e : Fin 1 → ZMod 3 := ![1]
    let D : Matrix (Fin 1) (Fin 1) (ZMod 3) → (Fin 1 → ZMod 3) → Bool → Bool :=
      fun _ b _ => decide (b 0 = 0)
    μ₀₁.map σ = μsign ∧
    (uniformOfFintype (BinarySignSample 3 1 1)).map binaryToSign =
      uniformOfFintype (BinarySignSample 3 1 1) ∧
    binaryToSign (A, A *ᵥ s + e) =
      ((2 : ZMod 3)⁻¹ • A, ((2 : ZMod 3)⁻¹ • A) *ᵥ σ s + e) ∧
    secretAdvantage μ₀₁ χ
        (fun A b c => D (binaryToSign (A, b)).1 (binaryToSign (A, b)).2 c) =
      secretAdvantage μsign χ D ∧
    (∃ f g, IsPolyTime f ∧ IsPolyTime g ∧
      f (binarySignSampleData (q := 3) (n := 1) (m := 1) (A, ![0])) =
        binarySignSampleData (binaryToSign (A, ![0])) ∧
      g (binarySignSampleData (q := 3) (n := 1) (m := 1) (A, ![0])) =
        binarySignSampleData (signToBinary (A, ![0]))) := by
  have h := binaryAndSignSecretsEquivalent (q := 3) (n := 1) (m := 1)
    (by decide) ⟨1, by decide⟩ (by decide) (by decide) (PMF.pure 1)
  rcases h with ⟨h1, _, _, _, _, _, h7, _, h9, h10, ⟨f, g, hf, hg, hfg⟩⟩
  refine ⟨h1, h7, (h9 !![2] ![1] ![1]).1,
    (h10 Bool (fun _ b _ => decide (b 0 = 0))).1,
    ⟨f, g, hf, hg, hfg 3 1 1 (by decide) ⟨1, by decide⟩ (by decide) (by decide) (!![2], ![0])⟩⟩

/-- Genuine negative boundary test: at $q = 4$, $n = 1$, $m = 1$ (all hypotheses $3 \le q$,
$1 \le n$, $1 \le m$ hold, violating only `Odd q`), the coupling identity for `binaryToSign`
fails at $A = [[1]]$, $s = [1]$, $e = [0]$. -/
theorem binaryAndSignSecrets_mod4_coupling_fails :
    let u : Fin 1 → ZMod 4 := fun _ => 1
    let σ : (Fin 1 → ZMod 4) → (Fin 1 → ZMod 4) := fun s => (2 : ZMod 4) • s - u
    let A : Matrix (Fin 1) (Fin 1) (ZMod 4) := !![1]
    let s : Fin 1 → ZMod 4 := ![1]
    let e : Fin 1 → ZMod 4 := ![0]
    binaryToSign (A, A *ᵥ s + e) ≠
      ((2 : ZMod 4)⁻¹ • A, ((2 : ZMod 4)⁻¹ • A) *ᵥ σ s + e) := by
  intro u σ A s e h
  have h2 := congrFun (congrArg Prod.snd h) 0
  simp only [binaryToSign, A, s, e, σ, u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, smul_eq_mul, mul_one, add_zero] at h2
  have hmul : (2 : ZMod 4) * (1 - (2 : ZMod 4)⁻¹) = (2 : ZMod 4) * ((2 : ZMod 4)⁻¹ * (2 - 1)) :=
    congrArg ((2 : ZMod 4) * ·) h2
  have h0 : (2 : ZMod 4) = 0 := by
    have h4 : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
    have hsub : (2 : ZMod 4) - 1 = 1 := by decide
    rw [hsub, mul_one, mul_sub, mul_one] at hmul
    have h2eq : (2 : ZMod 4) * (2 : ZMod 4)⁻¹ + (2 : ZMod 4) * (2 : ZMod 4)⁻¹ = (2 : ZMod 4) := by
      linear_combination -hmul
    have h4eq : ((2 : ZMod 4) * (2 : ZMod 4)) * (2 : ZMod 4)⁻¹ = (2 : ZMod 4) := by
      linear_combination h2eq
    rw [h4, zero_mul] at h4eq
    exact h4eq.symm
  exact absurd h0 (by decide)

end CSLibExtTest.ComputerScience.BinaryAndSignSecretsComplete
