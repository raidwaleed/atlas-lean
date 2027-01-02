/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Kraus
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.QuantumInformation.Finite.KnillLaflamme
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Subsystem codes: correctability on a subsystem

In operator quantum error correction the code space `C` of a finite-dimensional system `ℂ^n`
factors as `C ≅ A ⊗ B`; here this identification is an isometry `V : ℂ^(α × β) → ℂ^n`
(`Vᴴ * V = 1`) with range `C`, so the projector onto `C` is `P = V * Vᴴ` and the code state
`ρ_A ⊗ ρ_B` is `V * (ρ_A ⊗ₖ ρ_B) * Vᴴ`. Information is stored in `A` only. Noise with finitely
many Kraus operators `E a` (`∑ a, (E a)ᴴ * E a = 1`) is correctable on `A` if one recovery
channel `𝓡`, with Kraus operators `R r` (`∑ r, (R r)ᴴ * R r = 1`), sends the noisy image of
every product state `ρ_A ⊗ ρ_B` to `ρ_A ⊗ ρ_B'` for some state `ρ_B'` of `B`.

The main theorem `exists_recovery_iff` says that this holds exactly when
`P * (E a)ᴴ * E b * P = I_A ⊗ g_ab` (read on `C` through `V`) for some operators `g_ab` on `B`.

Sufficiency reduces to the Knill–Laflamme theorem
`MathlibExt.QuantumInformation.Finite.KnillLaflamme.isCorrectable_of_knillLaflamme`, applied to
the code `V (ℂ^α ⊗ |y₀⟩)` and the errors `E a V (I_A ⊗ |y⟩⟨y₀|) Vᴴ`. Necessity shows, by
positivity, that every Kraus operator `R r * E a * V` of the composite map has the form
`V * (I_A ⊗ L)`.

## References

* D. Kribs, R. Laflamme and D. Poulin, *Unified and generalized approach to quantum error
  correction*, Phys. Rev. Lett. 94 (2005), 180501, arXiv:quant-ph/0412076.
* D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev. Lett. 95
  (2005), 230504, arXiv:quant-ph/0508131.
-/

open scoped Matrix Kronecker ComplexOrder
open Matrix CompletelyPositiveMap

namespace MathlibExt.QuantumInformation.QuantumErrorCorrection.SubsystemCode

section Helpers

/-- The block `x ↦ W (x ⊗ |y⟩)` of a matrix `W` on `α × β`. -/
private def blk {n α β : Type*} (W : Matrix n (α × β) ℂ) (y : β) : Matrix n α ℂ :=
  Matrix.of fun m i => W m (i, y)

private theorem blk_mul {n n' α β : Type*} [Fintype n] (R : Matrix n' n ℂ)
    (W : Matrix n (α × β) ℂ) (y : β) : blk (R * W) y = R * blk W y := by
  ext m i
  simp [blk, Matrix.mul_apply]

private theorem blk_conjTranspose_mul_blk {n α β : Type*} [Fintype n]
    (W W' : Matrix n (α × β) ℂ) (y y' : β) :
    (blk W y)ᴴ * blk W' y' = Matrix.of fun i i' => (Wᴴ * W') (i, y) (i', y') := by
  ext i i'
  simp [blk, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem kronecker_sum {α β κ : Type*} (s : Finset κ) (A : Matrix α α ℂ)
    (B : κ → Matrix β β ℂ) : A ⊗ₖ (∑ k ∈ s, B k) = ∑ k ∈ s, A ⊗ₖ B k := by
  ext p q
  simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

/-- A matrix whose blocks are multiples of one block of `V` has the form `V * (1 ⊗ₖ C)`. -/
private theorem eq_mul_one_kronecker_of_blk {n α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (V W : Matrix n (α × β) ℂ) (y₀ : β) (c : β → ℂ)
    (h : ∀ y, blk W y = c y • blk V y₀) :
    W = V * ((1 : Matrix α α ℂ) ⊗ₖ Matrix.of fun y' y => if y' = y₀ then c y else 0) := by
  ext m ⟨i, y⟩
  have hy := congrFun (congrFun (h y) m) i
  simp only [blk, of_apply, Matrix.smul_apply, smul_eq_mul] at hy
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, hy,
    mul_comm]

private theorem trace_kraus {n r m : Type*} [Fintype n] [DecidableEq n] [Fintype r] [Fintype m]
    (K : r → Matrix m n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (X : Matrix n n ℂ) :
    trace (krausLinearMap K X) = trace X := by
  rw [krausLinearMap_apply, trace_sum]
  calc ∑ i, trace (K i * X * (K i)ᴴ) = ∑ i, trace ((K i)ᴴ * K i * X) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [trace_mul_comm, ← Matrix.mul_assoc]
    _ = trace X := by rw [← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

private theorem kraus_kraus_conj {n N ι m : Type*} [Fintype n] [Fintype N] [Fintype ι]
    [Fintype m] (R : N → Matrix n n ℂ) (E : ι → Matrix n n ℂ) (V : Matrix n m ℂ)
    (ρ : Matrix m m ℂ) :
    krausLinearMap R (krausLinearMap E (V * ρ * Vᴴ)) =
      ∑ p : N × ι, (R p.1 * E p.2 * V) * ρ * (R p.1 * E p.2 * V)ᴴ := by
  simp only [krausLinearMap_apply, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
    conjTranspose_mul, Matrix.mul_assoc]

/-- If a sum of terms `Q K_k B Bᴴ K_kᴴ Qᴴ` vanishes, then every `Q K_k B` vanishes. -/
private theorem mul_mul_eq_zero_of_sum {n m κ u u' : Type*} [Fintype n] [Fintype m]
    [Fintype κ] [Fintype u] (K : κ → Matrix n m ℂ) (B : Matrix m u ℂ) (Q : Matrix u' n ℂ)
    (h : Q * (∑ k, K k * (B * Bᴴ) * (K k)ᴴ) * Qᴴ = 0) (k : κ) : Q * K k * B = 0 := by
  set Y : κ → Matrix u' u ℂ := fun k => Q * K k * B with hYdef
  set X : Matrix u' (κ × u) ℂ := Matrix.of fun i p => Y p.1 i p.2 with hXdef
  have hX : X * Xᴴ = ∑ k, Y k * (Y k)ᴴ := by
    ext i i'
    simp only [hXdef, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, of_apply,
      Matrix.conjTranspose_apply]
  have hY : ∑ k, Y k * (Y k)ᴴ = Q * (∑ k, K k * (B * Bᴴ) * (K k)ᴴ) * Qᴴ := by
    simp only [hYdef, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
  have hX0 : X = 0 := self_mul_conjTranspose_eq_zero.1 (by rw [hX, hY, h])
  ext i j
  simpa [hXdef, hYdef] using congrFun (congrFun hX0 i) (k, j)

end Helpers

section Sufficiency

variable {n α β ι : Type*} [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι]

private theorem sufficiency (V : Matrix n (α × β) ℂ) (hV : Vᴴ * V = 1)
    (E : ι → Matrix n n ℂ) (hE : ∑ a, (E a)ᴴ * E a = 1)
    (h : ∀ a b, ∃ g : Matrix β β ℂ, Vᴴ * (E a)ᴴ * E b * V = (1 : Matrix α α ℂ) ⊗ₖ g) :
    ∃ (N : ℕ) (R : Fin N → Matrix n n ℂ), ∑ r, (R r)ᴴ * R r = 1 ∧
      ∀ ρA : Matrix α α ℂ, ∀ ρB : Matrix β β ℂ, ρA.PosSemidef → ρA.trace = 1 →
        ρB.PosSemidef → ρB.trace = 1 →
        ∃ ρB' : Matrix β β ℂ, ρB'.PosSemidef ∧ ρB'.trace = 1 ∧
          krausLinearMap R (krausLinearMap E (V * (ρA ⊗ₖ ρB) * Vᴴ)) =
            V * (ρA ⊗ₖ ρB') * Vᴴ := by
  classical
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨y₀⟩⟩
  · refine ⟨1, fun _ => 1, by simp, fun ρA ρB _ _ _ hB => ?_⟩
    simp [Matrix.trace] at hB
  choose g hg using h
  set J : Matrix n α ℂ := blk V y₀
  have hJ : Jᴴ * J = 1 := by
    rw [blk_conjTranspose_mul_blk, hV]
    ext i i'
    simp [Matrix.one_apply]
  have e1 : ∀ X : Matrix α n ℂ, Jᴴ * (J * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  set T : ι × β → Matrix n α ℂ := fun p => blk (E p.1 * V) p.2
  have hT : ∀ p q, (T p)ᴴ * T q = g p.1 q.1 p.2 q.2 • (1 : Matrix α α ℂ) := by
    intro p q
    have h1 : (E p.1 * V)ᴴ * (E q.1 * V) = (1 : Matrix α α ℂ) ⊗ₖ g p.1 q.1 := by
      rw [← hg]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [T]
    rw [blk_conjTranspose_mul_blk, h1]
    ext i i'
    simp [kroneckerMap_apply, Matrix.one_apply, mul_comm]
  obtain ⟨N, R, hR, hRA⟩ :=
    MathlibExt.QuantumInformation.Finite.KnillLaflamme.isCorrectable_of_knillLaflamme
      (J * Jᴴ) (by simp [conjTranspose_mul])
      (by rw [Matrix.mul_assoc, e1]) (fun p => T p * Jᴴ) (fun p q => by
        refine ⟨g p.1 q.1 p.2 q.2, ?_⟩
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, e1]
        rw [← Matrix.mul_assoc (T p)ᴴ, hT, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul])
  choose c hc using hRA
  have hRT : ∀ r p, R r * T p = c r p • J := by
    intro r p
    have := congrArg (· * J) (hc r p)
    simpa only [Matrix.mul_assoc, hJ, Matrix.mul_one, Matrix.smul_mul] using this
  set C : Fin N → ι → Matrix β β ℂ :=
    fun r a => Matrix.of fun y' y => if y' = y₀ then c r (a, y) else 0
  have hK : ∀ r a, R r * E a * V = V * ((1 : Matrix α α ℂ) ⊗ₖ C r a) := by
    intro r a
    refine eq_mul_one_kronecker_of_blk V _ y₀ (fun y => c r (a, y)) fun y => ?_
    rw [Matrix.mul_assoc, blk_mul]
    exact hRT r (a, y)
  refine ⟨N, R, hR, fun ρA ρB hA htA hB htB => ?_⟩
  have heq : krausLinearMap R (krausLinearMap E (V * (ρA ⊗ₖ ρB) * Vᴴ)) =
      V * (ρA ⊗ₖ ∑ p : Fin N × ι, C p.1 p.2 * ρB * (C p.1 p.2)ᴴ) * Vᴴ := by
    rw [kraus_kraus_conj, kronecker_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc R p.1 * E p.2 * V * (ρA ⊗ₖ ρB) * (R p.1 * E p.2 * V)ᴴ
        = V * ((1 : Matrix α α ℂ) ⊗ₖ C p.1 p.2) * (ρA ⊗ₖ ρB) *
            (V * ((1 : Matrix α α ℂ) ⊗ₖ C p.1 p.2))ᴴ := by rw [hK]
      _ = V * ((1 : Matrix α α ℂ) ⊗ₖ C p.1 p.2 * (ρA ⊗ₖ ρB) *
            ((1 : Matrix α α ℂ) ⊗ₖ (C p.1 p.2)ᴴ)) * Vᴴ := by
          rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
          simp only [Matrix.mul_assoc]
      _ = V * (ρA ⊗ₖ (C p.1 p.2 * ρB * (C p.1 p.2)ᴴ)) * Vᴴ := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨_, posSemidef_sum _ fun p _ => hB.mul_mul_conjTranspose_same _, ?_, heq⟩
  have htr := congrArg trace heq
  rw [trace_kraus R hR, trace_kraus E hE, trace_mul_cycle, hV, Matrix.one_mul,
    trace_mul_cycle, hV, Matrix.one_mul, trace_kronecker, trace_kronecker, htA, htB,
    one_mul, one_mul] at htr
  exact htr.symm

end Sufficiency

section Necessity

variable {n α β : Type*} [Fintype n] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- If a family `K k` sends every product state to a product state on the code whose `A` factor
is unchanged, then every `K k` has the form `V * (1 ⊗ₖ L)`. -/
private theorem eq_mul_one_kronecker_of_forall {κ : Type*} [Fintype κ]
    (V : Matrix n (α × β) ℂ) (hV : Vᴴ * V = 1) (K : κ → Matrix n (α × β) ℂ)
    (h : ∀ ρA : Matrix α α ℂ, ∀ ρB : Matrix β β ℂ, ρA.PosSemidef → ρA.trace = 1 →
        ρB.PosSemidef → ρB.trace = 1 →
        ∃ ρB' : Matrix β β ℂ, ∑ k, K k * (ρA ⊗ₖ ρB) * (K k)ᴴ = V * (ρA ⊗ₖ ρB') * Vᴴ)
    (k : κ) : ∃ L : Matrix β β ℂ, K k = V * ((1 : Matrix α α ℂ) ⊗ₖ L) := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨i₀⟩⟩
  · exact ⟨0, by ext m p; exact isEmptyElim p.1⟩
  have hss : ∀ j : β, (single j () (1 : ℂ)) * (single j () (1 : ℂ))ᴴ = single j j 1 := by
    intro j
    simp
  have hpsd1 : ∀ j : β, (single j j (1 : ℂ)).PosSemidef := by
    intro j
    rw [← hss]
    exact posSemidef_self_mul_conjTranspose _
  -- the basic vanishing statement, for `ρA = c • u uᴴ` and `ρB = |j⟩⟨j|`
  have hvan : ∀ (u : Matrix α Unit ℂ) (c : ℂ), c ≠ 0 → (c • (u * uᴴ)).PosSemidef →
      (c • (u * uᴴ)).trace = 1 → ∀ (j : β) (Q : Matrix Unit n ℂ),
      (∀ ρB' : Matrix β β ℂ, Q * (V * ((c • (u * uᴴ)) ⊗ₖ ρB') * Vᴴ) * Qᴴ = 0) →
      Q * K k * (u ⊗ₖ single j () (1 : ℂ)) = 0 := by
    intro u c hc hpsd htr j Q hQ
    obtain ⟨ρB', hρ⟩ := h _ (single j j 1) hpsd htr (hpsd1 j) (by simp)
    refine mul_mul_eq_zero_of_sum K _ Q ?_ k
    have hB : (u ⊗ₖ single j () (1 : ℂ)) * (u ⊗ₖ single j () (1 : ℂ))ᴴ =
        c⁻¹ • ((c • (u * uᴴ)) ⊗ₖ single j j 1) := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hss, smul_kronecker, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    have h2 := hQ ρB'
    rw [← hρ] at h2
    rw [hB]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum] at h2 ⊢
    rw [h2, smul_zero]
  have hst : ∀ i : α, (1 : ℂ) • (single i () (1 : ℂ) * (single i () (1 : ℂ))ᴴ) =
      single i i 1 := by
    intro i
    simp
  have hpsdA : ∀ i : α, ((1 : ℂ) • (single i () (1 : ℂ) * (single i () (1 : ℂ))ᴴ)).PosSemidef := by
    intro i
    rw [one_smul]
    exact posSemidef_self_mul_conjTranspose _
  have htrA : ∀ i : α, ((1 : ℂ) • (single i () (1 : ℂ) * (single i () (1 : ℂ))ᴴ)).trace = 1 := by
    intro i
    rw [hst]
    simp
  have hkr : ∀ (i : α) (j : β),
      single i () (1 : ℂ) ⊗ₖ single j () (1 : ℂ) = single (i, j) ((), ()) 1 := by
    intro i j
    simp [single_kronecker_single]
  have hsand : ∀ (x : Matrix Unit (α × β) ℂ) (Y : Matrix (α × β) (α × β) ℂ),
      x * Vᴴ * (V * Y * Vᴴ) * (x * Vᴴ)ᴴ = x * Y * xᴴ := by
    intro x Y
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, hV,
      Matrix.one_mul]
  -- step 1: `K k` maps into the range of `V`
  have hcol : (1 - V * Vᴴ) * K k = 0 := by
    have hQV : (1 - V * Vᴴ) * V = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
    ext m ⟨i, j⟩
    have h0 := hvan (single i () 1) 1 one_ne_zero (hpsdA i) (htrA i) j
      (single () m (1 : ℂ) * (1 - V * Vᴴ)) (fun ρB' => by
        rw [Matrix.mul_assoc (single () m (1 : ℂ)) (1 - V * Vᴴ),
          ← Matrix.mul_assoc (1 - V * Vᴴ), ← Matrix.mul_assoc (1 - V * Vᴴ), hQV,
          Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul])
    rw [hkr, Matrix.mul_assoc (single () m (1 : ℂ)) (1 - V * Vᴴ) (K k),
      single_mul_mul_single] at h0
    simpa using congrFun (congrFun h0 ()) ((), ())
  set Z : Matrix (α × β) (α × β) ℂ := Vᴴ * K k with hZdef
  have hKZ : K k = V * Z := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at hcol
    exact hcol
  have hVK : ∀ x : Matrix Unit (α × β) ℂ, x * Vᴴ * K k = x * Z := by
    intro x
    rw [Matrix.mul_assoc]
  -- step 2: `Z` does not move the `A` index
  have h2 : ∀ i i' : α, ∀ j j' : β, i' ≠ i → Z (i', j') (i, j) = 0 := by
    intro i i' j j' hne
    have h0 := hvan (single i () 1) 1 one_ne_zero (hpsdA i) (htrA i) j
      (single () (i', j') (1 : ℂ) * Vᴴ) (fun ρB' => by
        rw [hsand, hst, conjTranspose_single, single_mul_mul_single]
        simp [kroneckerMap_apply, Ne.symm hne])
    rw [hkr, hVK, single_mul_mul_single] at h0
    simpa using congrFun (congrFun h0 ()) ((), ())
  -- step 3: `Z` acts in the same way for every value of the `A` index
  have h3 : ∀ i i'' : α, ∀ j j' : β, i ≠ i'' → Z (i, j') (i, j) = Z (i'', j') (i'', j) := by
    intro i i'' j j' hne
    set u : Matrix α Unit ℂ := single i () 1 + single i'' () 1 with hu
    set c : ℂ := ((1 / 2 : ℝ) : ℂ) with hcdef
    have hc : c ≠ 0 := by norm_num [hcdef]
    have huu : u * uᴴ = single i i 1 + single i i'' 1 + single i'' i 1 + single i'' i'' 1 := by
      simp [hu, Matrix.add_mul, Matrix.mul_add]
      abel
    have hpsd : (c • (u * uᴴ)).PosSemidef :=
      (posSemidef_self_mul_conjTranspose u).smul (Complex.zero_le_real.mpr (by norm_num))
    have htr : (c • (u * uᴴ)).trace = 1 := by
      rw [trace_smul, huu, trace_add, trace_add, trace_add, trace_single_eq_same,
        trace_single_eq_same, trace_single_eq_of_ne i i'' (1 : ℂ) hne,
        trace_single_eq_of_ne i'' i (1 : ℂ) (Ne.symm hne), hcdef]
      norm_num
    have h0 := hvan u c hc hpsd htr j
      ((single () (i, j') (1 : ℂ) - single () (i'', j') 1) * Vᴴ) (fun ρB' => by
        rw [hsand, huu, conjTranspose_sub, conjTranspose_single, conjTranspose_single]
        simp only [Matrix.sub_mul, Matrix.mul_sub, single_mul_mul_single]
        simp [kroneckerMap_apply, hne, Ne.symm hne])
    rw [hVK, hu, add_kronecker, hkr, hkr] at h0
    simp only [Matrix.mul_add, Matrix.sub_mul, single_mul_mul_single] at h0
    have h00 := congrFun (congrFun h0 ()) ((), ())
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply_same, Matrix.zero_apply,
      one_mul, mul_one] at h00
    rw [h2 _ _ _ _ hne, h2 _ _ _ _ (Ne.symm hne)] at h00
    linear_combination h00
  refine ⟨Matrix.of fun j' j => Z (i₀, j') (i₀, j), ?_⟩
  rw [hKZ]
  congr 1
  ext ⟨i', j'⟩ ⟨i, j⟩
  simp only [kroneckerMap_apply, Matrix.one_apply, of_apply]
  split_ifs with hii
  · subst hii
    rw [one_mul]
    by_cases hi₀ : i' = i₀
    · rw [hi₀]
    · exact h3 _ _ _ _ hi₀
  · rw [zero_mul]
    exact h2 _ _ _ _ hii

end Necessity

/-- **Correctability on a subsystem (operator quantum error correction).** Let the code space
`C` of a finite-dimensional system `ℂ^n` factor as `C ≅ A ⊗ B`, given by an isometry
`V : ℂ^(α × β) → ℂ^n` (`Vᴴ * V = 1`) onto `C`, so that `P = V * Vᴴ` projects onto `C` and the
code state `ρ_A ⊗ ρ_B` is `V * (ρ_A ⊗ₖ ρ_B) * Vᴴ`. Let `E a` be the Kraus operators of a noise
channel (`∑ a, (E a)ᴴ * E a = 1`). Then the noise is correctable on `A`, that is, some recovery
channel `𝓡` with Kraus operators `R r` (`∑ r, (R r)ᴴ * R r = 1`) satisfies, for all states `ρ_A`
of `A` and `ρ_B` of `B`, `𝓡 (∑ a, E a (ρ_A ⊗ ρ_B) (E a)ᴴ) = ρ_A ⊗ ρ_B'` for some state `ρ_B'`
of `B`, if and only if for all `a, b` there is an operator `g_ab` on `B` with
`P * (E a)ᴴ * E b * P = I_A ⊗ g_ab` on `C`, i.e. `= V * (1 ⊗ₖ g_ab) * Vᴴ` (D. Kribs,
R. Laflamme and D. Poulin, Phys. Rev. Lett. 94 (2005), 180501, arXiv:quant-ph/0412076; D.
Poulin, Phys. Rev. Lett. 95 (2005), 230504, arXiv:quant-ph/0508131). -/
public theorem exists_recovery_iff {n α β ι : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
    (V : Matrix n (α × β) ℂ) (hV : Vᴴ * V = 1) (E : ι → Matrix n n ℂ)
    (hE : ∑ a, (E a)ᴴ * E a = 1) :
    (∃ (N : ℕ) (R : Fin N → Matrix n n ℂ), ∑ r, (R r)ᴴ * R r = 1 ∧
      ∀ ρA : Matrix α α ℂ, ∀ ρB : Matrix β β ℂ, ρA.PosSemidef → ρA.trace = 1 →
        ρB.PosSemidef → ρB.trace = 1 →
        ∃ ρB' : Matrix β β ℂ, ρB'.PosSemidef ∧ ρB'.trace = 1 ∧
          krausLinearMap R (krausLinearMap E (V * (ρA ⊗ₖ ρB) * Vᴴ)) =
            V * (ρA ⊗ₖ ρB') * Vᴴ) ↔
      ∀ a b, ∃ g : Matrix β β ℂ,
        V * Vᴴ * (E a)ᴴ * E b * (V * Vᴴ) = V * ((1 : Matrix α α ℂ) ⊗ₖ g) * Vᴴ := by
  constructor
  · rintro ⟨N, R, hR, hrec⟩ a b
    have hK := eq_mul_one_kronecker_of_forall V hV (fun p : Fin N × ι => R p.1 * E p.2 * V)
      (fun ρA ρB hA htA hB htB => by
        obtain ⟨ρB', -, -, hρ⟩ := hrec ρA ρB hA htA hB htB
        exact ⟨ρB', by rw [← kraus_kraus_conj]; exact hρ⟩)
    choose L hL using hK
    refine ⟨∑ r, (L (r, a))ᴴ * L (r, b), ?_⟩
    have hcore : Vᴴ * (E a)ᴴ * E b * V =
        (1 : Matrix α α ℂ) ⊗ₖ ∑ r, (L (r, a))ᴴ * L (r, b) := by
      calc Vᴴ * (E a)ᴴ * E b * V = Vᴴ * (E a)ᴴ * (∑ r, (R r)ᴴ * R r) * E b * V := by
            rw [hR, Matrix.mul_one]
        _ = ∑ r, (R r * E a * V)ᴴ * (R r * E b * V) := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
        _ = ∑ r, (1 : Matrix α α ℂ) ⊗ₖ ((L (r, a))ᴴ * L (r, b)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have ha : R r * E a * V = V * ((1 : Matrix α α ℂ) ⊗ₖ L (r, a)) := hL (r, a)
            have hb : R r * E b * V = V * ((1 : Matrix α α ℂ) ⊗ₖ L (r, b)) := hL (r, b)
            rw [ha, hb, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
              Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
              ← mul_kronecker_mul, Matrix.one_mul]
        _ = _ := (kronecker_sum _ _ _).symm
    calc V * Vᴴ * (E a)ᴴ * E b * (V * Vᴴ) = V * (Vᴴ * (E a)ᴴ * E b * V) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcore]
  · intro h
    refine sufficiency V hV E hE fun a b => ?_
    obtain ⟨g, hg⟩ := h a b
    refine ⟨g, ?_⟩
    calc Vᴴ * (E a)ᴴ * E b * V = (Vᴴ * V) * Vᴴ * ((E a)ᴴ * E b) * V * (Vᴴ * V) := by
          rw [hV, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc Vᴴ]
      _ = Vᴴ * (V * Vᴴ * (E a)ᴴ * E b * (V * Vᴴ)) * V := by
          simp only [Matrix.mul_assoc]
      _ = (Vᴴ * V) * ((1 : Matrix α α ℂ) ⊗ₖ g) * (Vᴴ * V) := by
          rw [hg]
          simp only [Matrix.mul_assoc]
      _ = (1 : Matrix α α ℂ) ⊗ₖ g := by rw [hV, Matrix.one_mul, Matrix.mul_one]

end MathlibExt.QuantumInformation.QuantumErrorCorrection.SubsystemCode
