/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Interpolating the generators of a standard-monomial ideal on a design (AIM, Question 47)

AIM workshop Computational algebraic statistics, problem list, Question 47 [Pistone]: take a design
of `N` distinct rational vectors `D = {v_1, …, v_N} ⊆ ℚ^d` and monomials `x^{α_1}, …, x^{α_N}` which
are linearly independent modulo the design ideal `I(D)`, and suppose these monomials are the
standard monomials of some monomial ideal `M = ⟨m_1, …, m_r⟩`. Since they are a basis of the
quotient space, each `m_i` has a unique representation as a linear combination of the `x^{α_j}`
modulo `I(D)`; this produces `r` polynomials `f_1, …, f_r` in `I(D)`. Are the only points on which
these polynomials vanish the design points, that is, is `V(f_1, …, f_r) = D`?
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Algebra.DesignInterpolationVarietyAIMComputationProblem61Wanted

/-!
Source: AIM workshop Computational algebraic statistics, problem list,
https://aimath.org/WWN/compalgstat/compalgstat.pdf, Question 47 (Pistone). UnsolvedMath record
UM-20001223 (`AIM-COMPUTATION-0061`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Reading choices. The source writes the polynomial ring as `ℚ[x_1, …, x_n]` with `D ⊆ ℚ^d`; the
variables are the `d` coordinates. Monomials are exponent vectors `α : Fin d →₀ ℕ`. The monomials
in `B` are linearly independent modulo `I(D)` when no nonzero combination of them vanishes on all
of `D`; `B` is the set of standard monomials of `M = ⟨x^g : g ∈ G⟩` when an exponent lies in `B`
exactly if no generator exponent `g ∈ G` divides it (`g ≤ α` coordinatewise). `c g` holds the
coefficients of the representation of `x^g` (only the values on `B` enter), and
`f_g = x^g - ∑_{α ∈ B} c g α x^α`. `V(f_1, …, f_r)` is the set of common complex zeros, compared
with `D` viewed in `ℂ^d`.
-/

open MvPolynomial

/-- `f_g = x^g - ∑_{α ∈ B} c_α x^α`, the generator `x^g` minus its representation in the monomials
of `B`. -/
noncomputable def interpolationDefect {d : ℕ} (B : Finset (Fin d →₀ ℕ)) (g : Fin d →₀ ℕ)
    (c : (Fin d →₀ ℕ) → ℚ) : MvPolynomial (Fin d) ℚ :=
  monomial g 1 - ∑ α ∈ B, monomial α (c α)

/-- Question 47 (Pistone): for every design `D ⊆ ℚ^d`, every set `B` of `|D|` monomials that are
linearly independent modulo `I(D)` and form the standard monomials of the monomial ideal generated
by `{x^g : g ∈ G}`, and every representation `c` of the generators modulo `I(D)`, the common complex
zeros of the polynomials `f_g` (`g ∈ G`) are exactly the points of `D`. -/
def designInterpolationVarietyIsDesign : Prop :=
  ∀ (d : ℕ) (D : Finset (Fin d → ℚ)) (B G : Finset (Fin d →₀ ℕ))
    (c : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) → ℚ),
    B.card = D.card →
    (∀ a : (Fin d →₀ ℕ) → ℚ, (∀ v ∈ D, eval v (∑ α ∈ B, monomial α (a α)) = 0) →
      ∀ α ∈ B, a α = 0) →
    (∀ α : Fin d →₀ ℕ, α ∈ B ↔ ∀ g ∈ G, ¬ g ≤ α) →
    (∀ g ∈ G, ∀ v ∈ D, eval v (interpolationDefect B g (c g)) = 0) →
    {z : Fin d → ℂ | ∀ g ∈ G, aeval z (interpolationDefect B g (c g)) = 0} =
      (fun v : Fin d → ℚ => fun i => (v i : ℂ)) '' (D : Set (Fin d → ℚ))

private noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b

private lemma exp2_apply_zero (a b : ℕ) : exp2 a b 0 = a := by
  simp [exp2]

private lemma exp2_apply_one (a b : ℕ) : exp2 a b 1 = b := by
  simp [exp2]

private lemma exp2_inj {a₁ b₁ a₂ b₂ : ℕ} (h : exp2 a₁ b₁ = exp2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  rw [exp2_apply_zero, exp2_apply_zero] at h0
  rw [exp2_apply_one, exp2_apply_one] at h1
  exact ⟨h0, h1⟩

private lemma exp2_eq_iff (α : Fin 2 →₀ ℕ) (a b : ℕ) :
    α = exp2 a b ↔ α 0 = a ∧ α 1 = b := by
  constructor
  · rintro rfl; exact ⟨exp2_apply_zero a b, exp2_apply_one a b⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa [exp2] using h0
    · simpa [exp2] using h1

private lemma eval_monomial_exp2 (v : Fin 2 → ℚ) (a b : ℕ) (r : ℚ) :
    eval v (monomial (exp2 a b) r) = r * (v 0) ^ a * (v 1) ^ b := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [exp2, mul_assoc]

private lemma aeval_monomial_exp2 (z : Fin 2 → ℂ) (a b : ℕ) (r : ℚ) :
    aeval z (monomial (exp2 a b) r) = (r : ℂ) * (z 0) ^ a * (z 1) ^ b := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [exp2, mul_assoc]

private def designD : Finset (Fin 2 → ℚ) :=
  {![0, 0], ![1, 1], ![2, 2], ![1, 0]}

private noncomputable def basisB : Finset (Fin 2 →₀ ℕ) :=
  {exp2 0 0, exp2 1 0, exp2 0 1, exp2 1 1}

private noncomputable def gensG : Finset (Fin 2 →₀ ℕ) :=
  {exp2 2 0, exp2 0 2}

private noncomputable def coeffC (g α : Fin 2 →₀ ℕ) : ℚ :=
  if g = exp2 2 0 then
    if α = exp2 1 0 then 1
    else if α = exp2 0 1 then -1
    else if α = exp2 1 1 then 1
    else 0
  else
    if α = exp2 1 1 then 1 else 0

private lemma sum_basisB_eval (v : Fin 2 → ℚ) (a : (Fin 2 →₀ ℕ) → ℚ) :
    eval v (∑ α ∈ basisB, monomial α (a α)) =
      a (exp2 0 0) + a (exp2 1 0) * v 0 + a (exp2 0 1) * v 1 +
      a (exp2 1 1) * v 0 * v 1 := by
  have h1 : exp2 0 0 ∉ ({exp2 1 0, exp2 0 1, exp2 1 1} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := (exp2_inj h).1; omega,
      fun h => by have := (exp2_inj h).2; omega,
      fun h => by have := (exp2_inj h).1; omega⟩
  have h2 : exp2 1 0 ∉ ({exp2 0 1, exp2 1 1} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := (exp2_inj h).1; omega,
      fun h => by have := (exp2_inj h).2; omega⟩
  have h3 : exp2 0 1 ∉ ({exp2 1 1} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_singleton]
    exact fun h => by have := (exp2_inj h).1; omega
  rw [basisB, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton, map_add, map_add, map_add,
    eval_monomial_exp2, eval_monomial_exp2, eval_monomial_exp2, eval_monomial_exp2]
  ring

private lemma sum_basisB_aeval (z : Fin 2 → ℂ) (a : (Fin 2 →₀ ℕ) → ℚ) :
    aeval z (∑ α ∈ basisB, monomial α (a α)) =
      (a (exp2 0 0) : ℂ) + (a (exp2 1 0) : ℂ) * z 0 + (a (exp2 0 1) : ℂ) * z 1 +
      (a (exp2 1 1) : ℂ) * z 0 * z 1 := by
  have h1 : exp2 0 0 ∉ ({exp2 1 0, exp2 0 1, exp2 1 1} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := (exp2_inj h).1; omega,
      fun h => by have := (exp2_inj h).2; omega,
      fun h => by have := (exp2_inj h).1; omega⟩
  have h2 : exp2 1 0 ∉ ({exp2 0 1, exp2 1 1} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := (exp2_inj h).1; omega,
      fun h => by have := (exp2_inj h).2; omega⟩
  have h3 : exp2 0 1 ∉ ({exp2 1 1} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_singleton]
    exact fun h => by have := (exp2_inj h).1; omega
  rw [basisB, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton, map_add, map_add, map_add,
    aeval_monomial_exp2, aeval_monomial_exp2, aeval_monomial_exp2, aeval_monomial_exp2]
  ring

private lemma basisB_card_eq_designD_card : basisB.card = designD.card := by
  have hB : basisB.card = 4 := by
    rw [basisB, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact fun h => by have := (exp2_inj h).1; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := (exp2_inj h).1; omega,
        fun h => by have := (exp2_inj h).2; omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := (exp2_inj h).1; omega,
        fun h => by have := (exp2_inj h).2; omega,
        fun h => by have := (exp2_inj h).1; omega⟩
  have hD : designD.card = 4 := by
    rw [designD, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      intro h; have := congrFun h 0; norm_num at this
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => by have := congrFun h 0; norm_num at this,
        fun h => by have := congrFun h 1; norm_num at this⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => by have := congrFun h 0; norm_num at this,
        fun h => by have := congrFun h 0; norm_num at this,
        fun h => by have := congrFun h 0; norm_num at this⟩
  rw [hB, hD]

/--
Resolved false: the problem list records that Question 47 was answered in the negative by Bernd
Sturmfels at the workshop. Source: AIM workshop Computational algebraic statistics, problem list,
https://aimath.org/WWN/compalgstat/compalgstat.pdf, Question 47 (Pistone); resolution: the same
list, note after Question 47 ("Question 47 was answered in the negative by Bernd Sturmfels at the
conference"), https://aimath.org/WWN/compalgstat/compalgstat.pdf.
-/
public theorem designInterpolationVarietyIsDesign_refuted :
    ¬ designInterpolationVarietyIsDesign := by
  intro hconj
  have heq := hconj 2 designD basisB gensG coeffC basisB_card_eq_designD_card ?_ ?_ ?_
  · -- Show z = ![3, 3] lies in the complex zero locus V(f_g : g ∈ G) but not in D
    let z : Fin 2 → ℂ := ![3, 3]
    have hz_mem : z ∈ {z : Fin 2 → ℂ | ∀ g ∈ gensG,
        aeval z (interpolationDefect basisB g (coeffC g)) = 0} := by
      intro g hg
      simp only [gensG, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · simp only [interpolationDefect, map_sub, aeval_monomial_exp2, sum_basisB_aeval,
          coeffC, ↓reduceIte]
        have h10 : exp2 0 0 ≠ exp2 1 0 := fun h => by have := (exp2_inj h).1; omega
        have h01 : exp2 0 0 ≠ exp2 0 1 := fun h => by have := (exp2_inj h).2; omega
        have h11 : exp2 0 0 ≠ exp2 1 1 := fun h => by have := (exp2_inj h).1; omega
        have h21 : exp2 0 1 ≠ exp2 1 0 := fun h => by have := (exp2_inj h).1; omega
        have h31 : exp2 1 1 ≠ exp2 1 0 := fun h => by have := (exp2_inj h).2; omega
        have h32 : exp2 1 1 ≠ exp2 0 1 := fun h => by have := (exp2_inj h).1; omega
        simp only [h10, h01, h11, h21, h31, h32, ↓reduceIte, z]
        norm_num
      · have hne : exp2 0 2 ≠ exp2 2 0 := fun h => by have := (exp2_inj h).1; omega
        have h11 : exp2 0 0 ≠ exp2 1 1 := fun h => by have := (exp2_inj h).1; omega
        have h21 : exp2 1 0 ≠ exp2 1 1 := fun h => by have := (exp2_inj h).2; omega
        have h31 : exp2 0 1 ≠ exp2 1 1 := fun h => by have := (exp2_inj h).1; omega
        simp only [interpolationDefect, map_sub, aeval_monomial_exp2, sum_basisB_aeval,
          coeffC, hne, h11, h21, h31, ↓reduceIte, z]
        norm_num
    rw [heq] at hz_mem
    rcases hz_mem with ⟨v, hv, hzv⟩
    have hv0 := congrFun hzv 0
    simp only [designD, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      (simp only [z, Matrix.cons_val_zero] at hv0; norm_num at hv0)
  · -- Linear independence of basisB on designD
    intro a ha α hα
    have h00 := ha ![0, 0] (by simp [designD])
    have h10 := ha ![1, 0] (by simp [designD])
    have h11 := ha ![1, 1] (by simp [designD])
    have h22 := ha ![2, 2] (by simp [designD])
    rw [sum_basisB_eval] at h00 h10 h11 h22
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00 h10 h11 h22
    have ha00 : a (exp2 0 0) = 0 := by linarith
    have ha10 : a (exp2 1 0) = 0 := by linarith
    have ha11 : a (exp2 1 1) = 0 := by linarith
    have ha01 : a (exp2 0 1) = 0 := by linarith
    simp only [basisB, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl <;> assumption
  · -- Standard monomial characterization: α ∈ basisB ↔ α 0 < 2 ∧ α 1 < 2
    intro α
    simp only [basisB, gensG, Finset.mem_insert, Finset.mem_singleton, exp2_eq_iff]
    constructor
    · intro h g hg hle
      have h0 : g 0 ≤ α 0 := hle 0
      have h1 : g 1 ≤ α 1 := hle 1
      rcases hg with ⟨hg0, _⟩ | ⟨_, hg1⟩ <;> omega
    · intro h
      have h0 : ¬ exp2 2 0 ≤ α := h (exp2 2 0) (Or.inl ⟨exp2_apply_zero 2 0, exp2_apply_one 2 0⟩)
      have h1 : ¬ exp2 0 2 ≤ α := h (exp2 0 2) (Or.inr ⟨exp2_apply_zero 0 2, exp2_apply_one 0 2⟩)
      rw [Finsupp.le_def, Fin.forall_fin_two, exp2_apply_zero, exp2_apply_one] at h0 h1
      omega
  · -- Interpolation defect vanishes on all points of designD
    intro g hg v hv
    simp only [gensG, Finset.mem_insert, Finset.mem_singleton] at hg
    simp only [designD, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hg with rfl | rfl
    · have h10 : exp2 0 0 ≠ exp2 1 0 := fun h => by have := (exp2_inj h).1; omega
      have h01 : exp2 0 0 ≠ exp2 0 1 := fun h => by have := (exp2_inj h).2; omega
      have h11 : exp2 0 0 ≠ exp2 1 1 := fun h => by have := (exp2_inj h).1; omega
      have h21 : exp2 0 1 ≠ exp2 1 0 := fun h => by have := (exp2_inj h).1; omega
      have h31 : exp2 1 1 ≠ exp2 1 0 := fun h => by have := (exp2_inj h).2; omega
      have h32 : exp2 1 1 ≠ exp2 0 1 := fun h => by have := (exp2_inj h).1; omega
      rcases hv with rfl | rfl | rfl | rfl <;>
        (simp only [interpolationDefect, map_sub, eval_monomial_exp2, sum_basisB_eval,
          coeffC, h10, h01, h11, h21, h31, h32, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num)
    · have hne : exp2 0 2 ≠ exp2 2 0 := fun h => by have := (exp2_inj h).1; omega
      have h11 : exp2 0 0 ≠ exp2 1 1 := fun h => by have := (exp2_inj h).1; omega
      have h21 : exp2 1 0 ≠ exp2 1 1 := fun h => by have := (exp2_inj h).2; omega
      have h31 : exp2 0 1 ≠ exp2 1 1 := fun h => by have := (exp2_inj h).1; omega
      rcases hv with rfl | rfl | rfl | rfl <;>
        (simp only [interpolationDefect, map_sub, eval_monomial_exp2, sum_basisB_eval,
          coeffC, hne, h11, h21, h31, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num)

end MathlibExt.Algebra.DesignInterpolationVarietyAIMComputationProblem61Wanted
