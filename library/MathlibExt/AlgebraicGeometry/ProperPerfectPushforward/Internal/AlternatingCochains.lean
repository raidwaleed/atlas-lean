/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fin.Parity
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Alternating cochains

Systems of groups indexed by finite sets, their alternating cochains and the double complexes of
cochains in two blocks of indices.

## Main declarations

* `AlternatingCochains.FinSys`, `AlternatingCochains.FinSys.alt`: the systems of groups on the
  finite sets, and their alternating cochains.
* `AlternatingCochains.FinSys.exactSeq_alt`: if the complex of all cochains is exact, so is the
  complex of alternating cochains, for systems with trace operators.
* `AlternatingCochains.FinSys.Boundedness.exists_sub_mem`: the comparison of two boundedness
  conditions on alternating cochains.
* `AlternatingCochains.altD_altH`: the contraction of the alternating chains of a set.
-/

@[expose] public section

/-! ## Alternating cochains of a system indexed by finite sets

A *system* attaches an abelian group `M n` to `Fin n` and a map `M n → M m` to every map `Fin n →
Fin m`, or only to every injection. Its cochain complex has the alternating sum of the maps that
skip one index as differential. The cochains that change sign under permutations form a subcomplex,
and so do the alternating cochains, which also vanish along maps with a repeated value. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

universe w

/- Abelian groups `M n` with functorial maps for the injections between the finite sets `Fin n`. -/
structure InjSys where
  /- The groups. -/
  M : ℕ → Type w
  [grp : ∀ n, AddCommGroup (M n)]
  /- The maps. -/
  pull : ∀ {n m : ℕ} (φ : Fin n → Fin m), Function.Injective φ → M n →+ M m
  pull_id : ∀ {n : ℕ} (x : M n), pull id Function.injective_id x = x
  pull_pull : ∀ {n m l : ℕ} (φ : Fin n → Fin m) (hφ : Function.Injective φ) (ψ : Fin m → Fin l)
    (hψ : Function.Injective ψ) (x : M n), pull ψ hψ (pull φ hφ x) = pull (ψ ∘ φ) (hψ.comp hφ) x

attribute [instance] InjSys.grp

namespace InjSys

variable (F : InjSys.{w})

private theorem pull_congr {n m : ℕ} {φ ψ : Fin n → Fin m} (h : φ = ψ) (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (x : F.M n) : F.pull φ hφ x = F.pull ψ hψ x := by subst h; rfl

/- The differential of the cochain complex. -/
def d (n : ℕ) : F.M n →+ F.M (n + 1) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.pull i.succAbove Fin.succAbove_right_injective

/- The differential on an element. -/
theorem d_apply (n : ℕ) (x : F.M n) : F.d n x = ∑ i : Fin (n + 1),
    (-1 : ℤ) ^ (i : ℕ) • F.pull i.succAbove Fin.succAbove_right_injective x :=
  AddMonoidHom.finsetSum_apply _ _ _

/- The differential squares to zero. -/
theorem d_d (n : ℕ) (x : F.M n) : F.d (n + 1) (F.d n x) = 0 := by
  have h : F.d (n + 1) (F.d n x) = ∑ p : Fin (n + 2) × Fin (n + 1),
      ((-1 : ℤ) ^ (p.1 + p.2 : ℕ)) • F.pull (p.1.succAbove ∘ p.2.succAbove)
        (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective) x := by
    rw [Fintype.sum_prod_type]
    simp only [d_apply, map_sum, map_zsmul, F.pull_pull, Finset.smul_sum, smul_smul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_)
    rw [pow_add, mul_comm]
  rw [h]
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨j, i⟩ -
    have e : (j.succAbove i).succAbove ∘ (i.predAbove j).succAbove = j.succAbove ∘ i.succAbove :=
      funext fun l => Fin.succAbove_succAbove_succAbove_predAbove j i l
    rw [F.pull_congr e _ (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective),
      Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, add_neg_cancel]
  · rintro ⟨j, i⟩ - - h
    exact Fin.succAbove_ne j i (Prod.ext_iff.mp h).1
  · rintro ⟨j, i⟩ -
    exact Prod.ext (Fin.succAbove_succAbove_predAbove j i) (Fin.predAbove_predAbove_succAbove j i)

/- The cochains that change sign under permutations. -/
def sgn (n : ℕ) : AddSubgroup (F.M n) where
  carrier := {x | ∀ σ : Equiv.Perm (Fin n), F.pull σ σ.injective x = (Equiv.Perm.sign σ : ℤ) • x}
  zero_mem' := fun _ => by rw [map_zero, smul_zero]
  add_mem' := fun hx hy σ => by rw [map_add, hx, hy, smul_add]
  neg_mem' := fun hx σ => by rw [map_neg, hx, smul_neg]

variable {F}

/- The sign rule follows from the one for transpositions of neighbours. -/
private theorem mem_sgn_of_adjacent {n : ℕ} {x : F.M (n + 1)}
    (h : ∀ j : Fin n, F.pull (Equiv.swap j.castSucc j.succ) (Equiv.injective _) x = -x) :
    x ∈ F.sgn (n + 1) := by
  intro σ
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem τ hτ =>
    obtain ⟨j, rfl⟩ := hτ
    rw [h j, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]
    simp
  | one =>
    rw [F.pull_congr Equiv.Perm.coe_one _ Function.injective_id, F.pull_id, Equiv.Perm.sign_one]
    simp
  | mul σ τ _ _ hσ hτ =>
    rw [F.pull_congr (Equiv.Perm.coe_mul σ τ) _ (σ.injective.comp τ.injective),
      ← F.pull_pull _ τ.injective _ σ.injective, hτ, map_zsmul, hσ, smul_smul,
      Equiv.Perm.sign_mul, mul_comm]
    simp

end InjSys

private theorem swap_comp_succAbove_left {n : ℕ} (j : Fin (n + 1)) :
    Equiv.swap j.castSucc j.succ ∘ j.castSucc.succAbove = j.succ.succAbove := by
  funext l
  rcases lt_trichotomy l j with h | rfl | h
  · rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h),
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h.le)]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_castSucc_iff.mpr h).ne
      (Fin.castSucc_lt_succ_iff.mpr h.le).ne
  · rw [Function.comp_apply, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self,
      Equiv.swap_apply_right]
  · rw [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _
      (Fin.castSucc_le_castSucc_iff.mpr h.le),
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr h)]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_succ_iff.mpr h.le).ne'
      (Fin.succ_lt_succ_iff.mpr h).ne'

private theorem swap_comp_succAbove_right {n : ℕ} (j : Fin (n + 1)) :
    Equiv.swap j.castSucc j.succ ∘ j.succ.succAbove = j.castSucc.succAbove := by
  rw [← swap_comp_succAbove_left j, ← Function.comp_assoc, ← Equiv.Perm.coe_mul,
    Equiv.swap_mul_self, Equiv.Perm.coe_one, Function.id_comp]

/- For other indices the transposition passes to the smaller set. -/
private theorem swap_comp_succAbove {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2))
    (h₁ : i ≠ j.castSucc)
    (h₂ : i ≠ j.succ) : ∃ τ : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign τ = -1 ∧
      Equiv.swap j.castSucc j.succ ∘ i.succAbove = i.succAbove ∘ τ := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h₁.symm
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h₂.symm
  have hab : a ≠ b := fun h => (Fin.castSucc_lt_succ (i := j)).ne (by rw [← ha, ← hb, h])
  refine ⟨Equiv.swap a b, Equiv.Perm.sign_swap hab, funext fun l => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← ha, ← hb]
  exact (Fin.succAbove_right_injective.swap_apply a b l)

namespace InjSys

variable {F : InjSys.{w}}

/- The differential preserves the cochains that change sign under permutations. -/
theorem d_mem_sgn {n : ℕ} {x : F.M n} (hx : x ∈ F.sgn n) : F.d n x ∈ F.sgn (n + 1) := by
  refine mem_sgn_of_adjacent fun j => ?_
  rcases n with _ | n
  · exact j.elim0
  let τ := Equiv.swap j.castSucc j.succ
  -- the transposition permutes the summands and changes their signs
  have hs : ∀ i : Fin (n + 2), Function.Injective i.succAbove := fun _ =>
    Fin.succAbove_right_injective
  have key : ∀ i : Fin (n + 2), F.pull τ τ.injective ((-1 : ℤ) ^ (i : ℕ) •
      F.pull i.succAbove (hs i) x) =
        -((-1 : ℤ) ^ ((τ i : Fin (n + 2)) : ℕ) • F.pull (τ i).succAbove (hs _) x) := by
    intro i
    rw [map_zsmul, F.pull_pull]
    by_cases h₁ : i = j.castSucc
    · subst h₁
      have h : τ j.castSucc = j.succ := Equiv.swap_apply_left _ _
      rw [F.pull_congr (swap_comp_succAbove_left j) _ (hs _), h, Fin.val_succ, pow_succ,
        mul_neg_one, neg_smul, neg_neg, Fin.val_castSucc]
    by_cases h₂ : i = j.succ
    · subst h₂
      have h : τ j.succ = j.castSucc := Equiv.swap_apply_right _ _
      rw [F.pull_congr (swap_comp_succAbove_right j) _ (hs _), h, Fin.val_succ, pow_succ,
        mul_neg_one, neg_smul, Fin.val_castSucc]
    · obtain ⟨τ', hτ', e⟩ := swap_comp_succAbove j i h₁ h₂
      have h : τ i = i := Equiv.swap_apply_of_ne_of_ne h₁ h₂
      rw [F.pull_congr e _ ((hs i).comp τ'.injective), h, ← F.pull_pull _ τ'.injective _ (hs i),
        hx τ', hτ']
      simp
  rw [d_apply, map_sum, Finset.sum_congr rfl fun i _ => key i, Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp τ fun i => (-1 : ℤ) ^ (i : ℕ) • F.pull i.succAbove (hs i) x

end InjSys

/- Abelian groups `M n` with functorial maps for all maps between the finite sets `Fin n`. -/
structure FinSys where
  /- The groups. -/
  M : ℕ → Type w
  [grp : ∀ n, AddCommGroup (M n)]
  /- The maps. -/
  pull : ∀ {n m : ℕ}, (Fin n → Fin m) → M n →+ M m
  pull_id : ∀ {n : ℕ} (x : M n), pull id x = x
  pull_pull : ∀ {n m l : ℕ} (φ : Fin n → Fin m) (ψ : Fin m → Fin l) (x : M n),
    pull ψ (pull φ x) = pull (ψ ∘ φ) x

attribute [instance] FinSys.grp

variable (F : FinSys.{w})

/- The system of the maps for injections. -/
private def FinSys.toInjSys : InjSys.{w} where
  M := F.M
  pull φ _ := F.pull φ
  pull_id := F.pull_id
  pull_pull φ _ ψ _ := F.pull_pull φ ψ

/- The differential of the cochain complex. -/
def FinSys.d (n : ℕ) : F.M n →+ F.M (n + 1) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.pull i.succAbove

/- The differential on an element. -/
theorem FinSys.d_apply (n : ℕ) (x : F.M n) :
    F.d n x = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.pull i.succAbove x :=
  AddMonoidHom.finsetSum_apply _ _ _

/- The differential squares to zero. -/
theorem FinSys.d_d (n : ℕ) (x : F.M n) : F.d (n + 1) (F.d n x) = 0 := F.toInjSys.d_d n x

/- The alternating cochains. -/
def FinSys.alt (n : ℕ) : AddSubgroup (F.M n) where
  carrier := {x | (∀ (m : ℕ) (φ : Fin n → Fin m), ¬ Function.Injective φ → F.pull φ x = 0) ∧
    ∀ σ : Equiv.Perm (Fin n), F.pull σ x = (Equiv.Perm.sign σ : ℤ) • x}
  zero_mem' := ⟨fun _ _ _ => map_zero _, fun _ => by rw [map_zero, smul_zero]⟩
  add_mem' := fun hx hy => ⟨fun m φ h => by rw [map_add, hx.1 m φ h, hy.1 m φ h, add_zero],
    fun σ => by rw [map_add, hx.2, hy.2, smul_add]⟩
  neg_mem' := fun hx => ⟨fun m φ h => by rw [map_neg, hx.1 m φ h, neg_zero],
    fun σ => by rw [map_neg, hx.2, smul_neg]⟩

variable {F}

/- Vanishing along repeated values follows from the sign rule and the case of the indices `0, 1`.
-/
private theorem vanish_of_sign {n : ℕ} {x : F.M (n + 2)}
    (hs : ∀ σ : Equiv.Perm (Fin (n + 2)), F.pull σ x = (Equiv.Perm.sign σ : ℤ) • x)
    (h : ∀ (m : ℕ) (φ : Fin (n + 2) → Fin m), φ 0 = φ 1 → F.pull φ x = 0)
    (m : ℕ) (φ : Fin (n + 2) → Fin m) (hφ : ¬ Function.Injective φ) : F.pull φ x = 0 := by
  obtain ⟨a, b, e, hab⟩ : ∃ a b, φ a = φ b ∧ a ≠ b := by
    simpa [Function.Injective] using hφ
  -- a permutation with `0 ↦ a` and `1 ↦ b`
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = a ∧ σ 1 = b := by
    let τ := Equiv.swap (0 : Fin (n + 2)) a
    refine ⟨Equiv.swap (τ 1) b * τ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hab]
      intro ha
      have : τ 0 = τ 1 := (Equiv.swap_apply_left _ _).trans ha
      exact absurd (τ.injective this) (by simp)
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have h2 : F.pull φ (F.pull σ x) = 0 := by
    rw [F.pull_pull]
    exact h m _ (by simp only [Function.comp_apply, h0, h1, e])
  rw [hs, map_zsmul] at h2
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs' | hs' <;> rw [hs'] at h2 <;>
    simpa using h2

/- The differential of an alternating cochain is alternating. -/
theorem d_mem_alt {n : ℕ} {x : F.M n} (hx : x ∈ F.alt n) : F.d n x ∈ F.alt (n + 1) := by
  have hs : ∀ σ : Equiv.Perm (Fin (n + 1)),
      F.pull σ (F.d n x) = (Equiv.Perm.sign σ : ℤ) • F.d n x :=
    InjSys.d_mem_sgn (F := F.toInjSys) hx.2
  refine ⟨?_, hs⟩
  rcases n with _ | n
  · intro m φ h
    exact absurd (fun a b _ => Subsingleton.elim (α := Fin 1) a b) h
  refine vanish_of_sign hs fun m φ e => ?_
  rw [FinSys.d_apply, map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : φ ∘ (0 : Fin (n + 2)).succAbove = φ ∘ (Fin.succ (0 : Fin (n + 1))).succAbove := by
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succ_succAbove_zero]
      exact e.symm
    · simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succ_succAbove_succ]
  have h2 : ∀ i : Fin n, F.pull φ ((-1 : ℤ) ^ ((i.succ.succ : Fin (n + 2)) : ℕ) •
      F.pull (i.succ.succ : Fin (n + 2)).succAbove x) = 0 := fun i => by
    rw [map_zsmul, F.pull_pull, hx.1, smul_zero]
    intro hinj
    rcases n with _ | n
    · exact i.elim0
    have : (0 : Fin (n + 2)) = 1 := hinj (by
      simp only [Function.comp_apply]
      rw [Fin.succ_succAbove_zero, ← Fin.succ_zero_eq_one, Fin.succ_succAbove_succ,
        Fin.succ_succAbove_zero]
      exact e)
    exact absurd this (by simp)
  rw [Finset.sum_eq_zero fun i _ => h2 i, add_zero, map_zsmul, map_zsmul, F.pull_pull, F.pull_pull,
    h0]
  simp

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end

@[expose] public section

/-! ## Double complexes with exact rows, and contractions

In a first quadrant double complex whose rows are exact and whose columns are exact except possibly
for the first one, the first column is exact as well. A contraction of a system of finite sets gives
a homotopy from the identity of its cochain complex to zero, and it preserves the alternating
cochains. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

universe w

/- A sequence of groups and maps is exact: the first map is injective, and the kernel of every
other map is the image of the one before. -/
def ExactSeq {D : ℕ → Type w} [∀ n, AddCommGroup (D n)] (d : ∀ n, D n →+ D (n + 1)) : Prop :=
  (∀ x : D 0, d 0 x = 0 → x = 0) ∧ ∀ n, ∀ x : D (n + 1), d (n + 1) x = 0 → ∃ y, d n y = x

section DoubleComplex

variable {D : ℕ → ℕ → Type w} [∀ p q, AddCommGroup (D p q)]
  {δ : ∀ p q, D p q →+ D (p + 1) q} {del : ∀ p q, D p q →+ D p (q + 1)}

/- The step of the diagram chase. Let the two differentials square to zero and commute, let all rows
be exact, and let all columns be exact except possibly the one of second index zero. Then every
element of `D (p + 1) (q + 2)` that both differentials send to zero is the image of an element of
`D p (q + 1)` under the composite of the two differentials. -/
private theorem exists_of_cocycle (hδ : ∀ p q x, δ (p + 1) q (δ p q x) = 0)
    (hcomm : ∀ p q x, δ p (q + 1) (del p q x) = del (p + 1) q (δ p q x))
    (hdel : ∀ p q x, del p (q + 1) (del p q x) = 0) (hrow : ∀ p, ExactSeq (del p))
    (hcol : ∀ q, ExactSeq fun p => δ p (q + 1)) (p : ℕ) :
    ∀ q (z : D (p + 1) (q + 2)), δ (p + 1) (q + 2) z = 0 → del (p + 1) (q + 2) z = 0 →
      ∃ u : D p (q + 1), δ p (q + 2) (del p (q + 1) u) = z := by
  induction p with
  | zero =>
    intro q z hz hz'
    obtain ⟨w, rfl⟩ := (hcol (q + 1)).2 0 z hz
    obtain ⟨u, rfl⟩ := (hrow 0).2 (q + 1) w ((hcol (q + 2)).1 _ ((hcomm _ _ _).trans hz'))
    exact ⟨u, rfl⟩
  | succ p ih =>
    intro q z hz hz'
    obtain ⟨w, rfl⟩ := (hcol (q + 1)).2 (p + 1) z hz
    -- correct `w` so that it becomes a cocycle for the second differential
    obtain ⟨u, hu⟩ := ih (q + 1) (del (p + 1) (q + 2) w) ((hcomm _ _ _).trans hz') (hdel _ _ _)
    obtain ⟨v, hv⟩ := (hrow (p + 1)).2 (q + 1) (w - δ p (q + 2) u) (by
      rw [map_sub, ← hcomm, hu, sub_self])
    refine ⟨v, ?_⟩
    rw [hv, map_sub, hδ, sub_zero]

/- **The first column is exact** if all rows and all other columns are. -/
private theorem exactSeq_first_column (hδ : ∀ p q x, δ (p + 1) q (δ p q x) = 0)
    (hcomm : ∀ p q x, δ p (q + 1) (del p q x) = del (p + 1) q (δ p q x))
    (hdel : ∀ p q x, del p (q + 1) (del p q x) = 0) (hrow : ∀ p, ExactSeq (del p))
    (hcol : ∀ q, ExactSeq fun p => δ p (q + 1)) : ExactSeq fun p => δ p 0 := by
  refine ⟨fun x hx => (hrow 0).1 x ((hcol 0).1 _ ?_), fun p x hx => ?_⟩
  · exact (hcomm _ _ _).trans (by rw [show δ 0 0 x = 0 from hx, map_zero])
  · obtain ⟨y, hy⟩ := (hcol 0).2 p (del (p + 1) 0 x)
      ((hcomm _ _ _).trans (by rw [show δ (p + 1) 0 x = 0 from hx, map_zero]))
    replace hy : δ p 1 y = del (p + 1) 0 x := hy
    have hy' : δ p 2 (del p 1 y) = 0 := by rw [hcomm, hy, hdel]
    obtain ⟨y', h1, h2⟩ : ∃ y', δ p 1 y' = del (p + 1) 0 x ∧ del p 1 y' = 0 := by
      rcases p with _ | p
      · exact ⟨y, hy, (hcol 1).1 _ hy'⟩
      · obtain ⟨u, hu⟩ := exists_of_cocycle hδ hcomm hdel hrow hcol p 0 _ hy' (hdel _ _ _)
        exact ⟨y - δ p 1 u, by rw [map_sub, hδ, sub_zero, hy], by
          rw [map_sub, ← hcomm, hu, sub_self]⟩
    obtain ⟨v, rfl⟩ := (hrow p).2 0 y' h2
    refine ⟨v, sub_eq_zero.mp ((hrow (p + 1)).1 _ ?_)⟩
    rw [map_sub, ← hcomm, h1, sub_self]

end DoubleComplex

/- A contraction of a system: maps that remove the first index and are compatible with the maps of
the other indices. -/
structure Contraction (F : FinSys.{w}) where
  /- The maps that remove the first index. -/
  h : ∀ n, F.M (n + 1) →+ F.M n
  h_succ : ∀ n (x : F.M n), h n (F.pull Fin.succ x) = x
  h_cons : ∀ {n m : ℕ} (φ : Fin n → Fin m) (x : F.M (n + 1)),
    h m (F.pull (Fin.cons 0 (Fin.succ ∘ φ) : Fin (n + 1) → Fin (m + 1)) x) = F.pull φ (h n x)

variable {F : FinSys.{w}} (C : Contraction F)

include C in
/- The contraction is a homotopy. -/
private theorem Contraction.h_d {n : ℕ} (x : F.M (n + 1)) :
    C.h (n + 1) (F.d (n + 1) x) = x - F.d n (C.h n x) := by
  have hc : ∀ i : Fin (n + 1), (i.succ.succAbove : Fin (n + 1) → Fin (n + 2)) =
      Fin.cons 0 (Fin.succ ∘ i.succAbove) := fun i => by
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [Fin.succ_succAbove_zero, Fin.cons_zero]
    · rw [Fin.succ_succAbove_succ, Fin.cons_succ]; rfl
  rw [FinSys.d_apply, map_sum, Fin.sum_univ_succ, FinSys.d_apply, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · have h0 : ((0 : Fin (n + 2)).succAbove : Fin (n + 1) → Fin (n + 2)) = Fin.succ :=
      funext fun l => Fin.succAbove_zero_apply l
    rw [h0, map_zsmul, C.h_succ]; simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hc, C.h_cons, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

include C in
/- The contraction is a retraction of the first differential. -/
private theorem Contraction.h_d_zero (x : F.M 0) : C.h 0 (F.d 0 x) = x := by
  rw [FinSys.d_apply, Fin.sum_univ_one, map_zsmul]
  have h0 : ((0 : Fin 1).succAbove : Fin 0 → Fin 1) = Fin.succ := Subsingleton.elim _ _
  rw [h0, C.h_succ]; simp

/- The contraction preserves alternating cochains. -/
private theorem Contraction.h_mem_alt {n : ℕ} {x : F.M (n + 1)} (hx : x ∈ F.alt (n + 1)) :
    C.h n x ∈ F.alt n := by
  refine ⟨fun m φ hφ => ?_, fun σ => ?_⟩
  · rw [← C.h_cons, hx.1, map_zero]
    intro hinj
    refine hφ fun a b hab => Fin.succ_injective _ (hinj ?_)
    rw [Fin.cons_succ, Fin.cons_succ, Function.comp_apply, Function.comp_apply, hab]
  · have e : (Fin.cons 0 (Fin.succ ∘ σ) : Fin (n + 1) → Fin (n + 1)) =
        Equiv.Perm.decomposeFin.symm (0, σ) := by
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp
      · simp
    rw [← C.h_cons, e, hx.2, map_zsmul, Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul]

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end

@[expose] public section

/-! ## Exactness of the complex of alternating cochains

A system of finite sets extends to all finite types. If its full cochain complex is exact and there
are operators that play the role of multiplication by elements of trace one, then the complex of
alternating cochains is exact (`exactSeq_alt`). -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

universe w

namespace FinSys

variable (F : FinSys.{w})

/- The value of a system on a finite type. -/
abbrev On (S : Type) : Type w := F.M (Nat.card S)

variable {S S' S'' : Type} [Finite S] [Finite S'] [Finite S'']

/- The map of a system attached to a map of finite types. -/
noncomputable def pl (φ : S → S') : F.On S →+ F.On S' :=
  F.pull (Finite.equivFin S' ∘ φ ∘ (Finite.equivFin S).symm)

/- The identity map induces the identity. -/
theorem pl_id (x : F.On S) : F.pl id x = x := by
  have h : (Finite.equivFin S ∘ id ∘ (Finite.equivFin S).symm) = id := by funext l; simp
  rw [pl, h, F.pull_id]

/- The maps of a system are functorial for finite types. -/
theorem pl_pl (φ : S → S') (ψ : S' → S'') (x : F.On S) : F.pl ψ (F.pl φ x) = F.pl (ψ ∘ φ) x := by
  rw [pl, pl, F.pull_pull, pl]
  congr 2
  funext l
  simp

/- Equal composites induce equal composites. -/
private theorem pl_pl_of_eq {S₀ : Type} [Finite S₀] {φ : S → S'} {ψ : S' → S''} {φ' : S → S₀}
    {ψ' : S₀ → S''} (h : ψ ∘ φ = ψ' ∘ φ') (x : F.On S) :
    F.pl ψ (F.pl φ x) = F.pl ψ' (F.pl φ' x) := by rw [pl_pl, pl_pl, h]

/- A map with a left inverse induces a map with a left inverse. -/
private theorem pl_pl_of_eq_id {φ : S → S'} {ψ : S' → S} (h : ψ ∘ φ = id) (x : F.On S) :
    F.pl ψ (F.pl φ x) = x := by rw [pl_pl, h, pl_id]

/- The value on a type with `n` elements. -/
noncomputable def onEquiv {n : ℕ} (e : Fin n ≃ S) : F.M n ≃+ F.On S where
  toFun := F.pull (Finite.equivFin S ∘ e)
  invFun := F.pull (e.symm ∘ (Finite.equivFin S).symm)
  left_inv x := by
    rw [F.pull_pull]
    have h : (e.symm ∘ (Finite.equivFin S).symm) ∘ (Finite.equivFin S ∘ e) = id := by
      funext l; simp
    rw [h, F.pull_id]
  right_inv x := by
    rw [F.pull_pull]
    have h : (Finite.equivFin S ∘ e) ∘ (e.symm ∘ (Finite.equivFin S).symm) = id := by
      funext l; simp
    rw [h, F.pull_id]
  map_add' := map_add _

private theorem pl_onEquiv {n m : ℕ} (e : Fin n ≃ S) (e' : Fin m ≃ S') (φ : Fin n → Fin m)
    (ψ : S → S')
    (h : ∀ l, ψ (e l) = e' (φ l)) (x : F.M n) :
    F.pl ψ (F.onEquiv e x) = F.onEquiv e' (F.pull φ x) := by
  change F.pull _ (F.pull _ x) = F.pull _ (F.pull φ x)
  rw [F.pull_pull, F.pull_pull]
  congr 2
  funext l
  simp [h]

/- The system of cochains in a second block of indices, next to a fixed first block. -/
noncomputable def sh (S : Type) [Finite S] : FinSys.{w} where
  M n := F.On (S ⊕ Fin n)
  pull φ := F.pl (Sum.map id φ)
  pull_id x := by rw [Sum.map_id_id, F.pl_id]
  pull_pull φ ψ x := by rw [F.pl_pl, Sum.map_comp_map, Function.id_comp]

/- The system of cochains in a first block of indices, next to a fixed second block. -/
noncomputable def shR (T : Type) [Finite T] : FinSys.{w} where
  M n := F.On (Fin n ⊕ T)
  pull φ := F.pl (Sum.map φ id)
  pull_id x := by rw [Sum.map_id_id, F.pl_id]
  pull_pull φ ψ x := by rw [F.pl_pl, Sum.map_comp_map, Function.id_comp]

/- A point of the first block gives a contraction. -/
private noncomputable def shContraction (s : S) : Contraction (F.sh S) where
  h n := F.pl (Sum.elim Sum.inl (Fin.cons (Sum.inl s) Sum.inr) : S ⊕ Fin (n + 1) → S ⊕ Fin n)
  h_succ n x := F.pl_pl_of_eq_id (funext fun l => by rcases l with l | l <;> simp) _
  h_cons {n m} φ x := F.pl_pl_of_eq (funext fun l => by
    rcases l with l | l
    · simp
    · refine Fin.cases ?_ (fun l => ?_) l <;> simp) _

/- A point of the second block gives a contraction. -/
private noncomputable def shRContraction (t : S) : Contraction (F.shR S) where
  h n := F.pl (Sum.elim (Fin.cons (Sum.inr t) Sum.inl) Sum.inr : Fin (n + 1) ⊕ S → Fin n ⊕ S)
  h_succ n x := F.pl_pl_of_eq_id (funext fun l => by rcases l with l | l <;> simp) _
  h_cons {n m} φ x := F.pl_pl_of_eq (funext fun l => by
    rcases l with l | l
    · refine Fin.cases ?_ (fun l => ?_) l <;> simp
    · simp) _

/- Maps in the two blocks commute. -/
private theorem pl_comm {p p' q q' : ℕ} (φ : Fin p → Fin p') (ψ : Fin q → Fin q')
    (x : F.On (Fin p ⊕ Fin q)) :
    F.pl (Sum.map φ id) (F.pl (Sum.map id ψ) x) = F.pl (Sum.map id ψ) (F.pl (Sum.map φ id) x) := by
  rw [F.pl_pl, F.pl_pl, Sum.map_comp_map, Sum.map_comp_map]
  rfl

/- The cochains in two blocks that alternate in the first block. -/
noncomputable def altL (p : ℕ) (T : Type) [Finite T] : AddSubgroup (F.On (Fin p ⊕ T)) :=
  (F.shR T).alt p

/- The conditions for a cochain in two blocks to alternate in the first block. -/
theorem mem_altL {p : ℕ} {T : Type} [Finite T] {x : F.On (Fin p ⊕ T)} : x ∈ F.altL p T ↔
    (∀ (m : ℕ) (φ : Fin p → Fin m), ¬ Function.Injective φ → F.pl (Sum.map φ id) x = 0) ∧
      ∀ σ : Equiv.Perm (Fin p), F.pl (Sum.map σ id) x = (Equiv.Perm.sign σ : ℤ) • x := Iff.rfl

/- The differential in the second block. -/
noncomputable def shD (S : Type) [Finite S] (n : ℕ) : F.On (S ⊕ Fin n) →+ F.On (S ⊕ Fin (n + 1)) :=
  (F.sh S).d n

/- The differential in the second block on an element. -/
private theorem shD_apply (n : ℕ) (x : F.On (S ⊕ Fin n)) : F.shD S n x =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.pl (Sum.map id i.succAbove) x :=
  (F.sh S).d_apply n x

/- The differential in the first block. -/
noncomputable def shRD (S : Type) [Finite S] (n : ℕ) :
    F.On (Fin n ⊕ S) →+ F.On (Fin (n + 1) ⊕ S) := (F.shR S).d n

/- The differential in the first block on an element. -/
theorem shRD_apply (n : ℕ) (x : F.On (Fin n ⊕ S)) : F.shRD S n x =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.pl (Sum.map i.succAbove id) x :=
  (F.shR S).d_apply n x

/- The differential on alternating cochains. -/
noncomputable def altD (n : ℕ) : F.alt n →+ F.alt (n + 1) :=
  ((F.d n).comp (F.alt n).subtype).codRestrict _ fun x => d_mem_alt x.2

/- Operators on the cochains in two blocks that behave like multiplication by an element of trace
one on the first block. -/
structure TraceOps where
  /- The operators. -/
  e : ∀ p q : ℕ, F.On (Fin p ⊕ Fin q) →+ F.On (Fin p ⊕ Fin q)
  natural : ∀ {p q q' : ℕ} (ψ : Fin q → Fin q') (x : F.On (Fin p ⊕ Fin q)),
    e p q' (F.pl (Sum.map id ψ) x) = F.pl (Sum.map id ψ) (e p q x)
  vanish : ∀ {p q m : ℕ} (φ : Fin p → Fin m), ¬ Function.Injective φ →
    ∀ x : F.On (Fin p ⊕ Fin q), F.pl (Sum.map φ id) (e p q x) = 0
  sum : ∀ {p q : ℕ}, ∀ x ∈ F.altL p (Fin q),
    ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) • F.pl (Sum.map σ id) (e p q x) = x

/- Being alternating in the first block is stable under maps in the second block. -/
private theorem pl_mem_altL {p q q' : ℕ} (ψ : Fin q → Fin q') {x : F.On (Fin p ⊕ Fin q)}
    (hx : x ∈ F.altL p (Fin q)) : F.pl (Sum.map id ψ) x ∈ F.altL p (Fin q') := by
  rw [mem_altL] at hx ⊢
  refine ⟨fun m φ hφ => ?_, fun σ => ?_⟩
  · rw [F.pl_comm, hx.1 m φ hφ, map_zero]
  · rw [F.pl_comm, hx.2 σ, map_zsmul]

/- The differential in the second block preserves alternation in the first block. -/
theorem shD_mem_altL {p q : ℕ} {x : F.On (Fin p ⊕ Fin q)} (hx : x ∈ F.altL p (Fin q)) :
    F.shD (Fin p) q x ∈ F.altL p (Fin (q + 1)) := by
  rw [shD_apply]
  exact sum_mem fun i _ => zsmul_mem (F.pl_mem_altL _ hx) _

/- The differential in the first block preserves alternation in the first block. -/
theorem shRD_mem_altL {p q : ℕ} {x : F.On (Fin p ⊕ Fin q)} (hx : x ∈ F.altL p (Fin q)) :
    F.shRD (Fin q) p x ∈ F.altL (p + 1) (Fin q) := d_mem_alt (F := F.shR (Fin q)) hx

/- The differential in the second block on cochains that alternate in the first block. -/
noncomputable def rowD (p q : ℕ) : F.altL p (Fin q) →+ F.altL p (Fin (q + 1)) :=
  ((F.shD (Fin p) q).comp (F.altL p (Fin q)).subtype).codRestrict _ fun x => F.shD_mem_altL x.2

/- The differential in the first block on cochains that alternate in the first block. -/
noncomputable def colD (p q : ℕ) : F.altL p (Fin q) →+ F.altL (p + 1) (Fin q) :=
  ((F.shRD (Fin q) p).comp (F.altL p (Fin q)).subtype).codRestrict _ fun x => F.shRD_mem_altL x.2

/- The differentials in the two blocks commute. -/
private theorem shRD_shD (p q : ℕ) (x : F.On (Fin p ⊕ Fin q)) :
    F.shRD (Fin (q + 1)) p (F.shD (Fin p) q x) = F.shD (Fin (p + 1)) q (F.shRD (Fin q) p x) := by
  rw [shRD_apply, shD_apply, shD_apply, shRD_apply]
  simp only [map_sum, map_zsmul, Finset.smul_sum, F.pl_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

variable {F}

/- The symmetrisation of a cochain. -/
private noncomputable def TraceOps.symm (E : F.TraceOps) (p q : ℕ) :
    F.On (Fin p ⊕ Fin q) →+ F.On (Fin p ⊕ Fin q) :=
  ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) • (F.pl (Sum.map σ id)).comp (E.e p q)

/- The symmetrisation of an element. -/
private theorem TraceOps.symm_apply (E : F.TraceOps) {p q : ℕ} (y : F.On (Fin p ⊕ Fin q)) :
    E.symm p q y = ∑ σ : Equiv.Perm (Fin p),
      (Equiv.Perm.sign σ : ℤ) • F.pl (Sum.map σ id) (E.e p q y) :=
  AddMonoidHom.finsetSum_apply _ _ _

/- The symmetrisation of a cochain alternates in the first block. -/
private theorem TraceOps.symm_mem (E : F.TraceOps) {p q : ℕ} (y : F.On (Fin p ⊕ Fin q)) :
    E.symm p q y ∈ F.altL p (Fin q) := by
  rw [mem_altL, E.symm_apply]
  refine ⟨fun m φ hφ => ?_, fun τ => ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [map_zsmul, F.pl_pl, Sum.map_comp_map, Function.id_comp, E.vanish, smul_zero]
    exact fun h => hφ (by simpa using h)
  · rw [map_sum, Finset.smul_sum]
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans (Equiv.sum_comp (Equiv.mulLeft τ)
      fun σ => (Equiv.Perm.sign τ : ℤ) • (Equiv.Perm.sign σ : ℤ) •
        F.pl (Sum.map σ id) (E.e p q y))
    rw [map_zsmul, F.pl_pl, Sum.map_comp_map, Function.id_comp, smul_smul, Equiv.coe_mulLeft,
      Equiv.Perm.sign_mul, Units.val_mul, ← mul_assoc, Int.units_coe_mul_self, one_mul]
    rfl

/- The symmetrisation commutes with the differential in the second block. -/
private theorem TraceOps.shD_symm (E : F.TraceOps) {p q : ℕ} (y : F.On (Fin p ⊕ Fin q)) :
    F.shD (Fin p) q (E.symm p q y) = E.symm p (q + 1) (F.shD (Fin p) q y) := by
  have h : ∀ (ψ : Fin q → Fin (q + 1)), F.pl (Sum.map id ψ) (E.symm p q y) =
      E.symm p (q + 1) (F.pl (Sum.map id ψ) y) := fun ψ => by
    rw [E.symm_apply, E.symm_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_zsmul, ← F.pl_comm, E.natural]
  rw [shD_apply, shD_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, h]

end FinSys

/- Exactness passes along isomorphisms. -/
private theorem ExactSeq.of_equiv {D D' : ℕ → Type w} [∀ n, AddCommGroup (D n)]
    [∀ n, AddCommGroup (D' n)]
    {d : ∀ n, D n →+ D (n + 1)} {d' : ∀ n, D' n →+ D' (n + 1)} (h : ExactSeq d)
    (e : ∀ n, D n ≃+ D' n) (he : ∀ n x, e (n + 1) (d n x) = d' n (e n x)) : ExactSeq d' := by
  have he' : ∀ n x, d n ((e n).symm x) = (e (n + 1)).symm (d' n x) := fun n x => by
    rw [AddEquiv.eq_symm_apply, he, AddEquiv.apply_symm_apply]
  refine ⟨fun x hx => ?_, fun n x hx => ?_⟩
  · have := h.1 ((e 0).symm x) (by rw [he', hx, map_zero])
    simpa using this
  · obtain ⟨y, hy⟩ := h.2 n ((e (n + 1)).symm x) (by rw [he', hx, map_zero])
    exact ⟨e n y, by rw [← he, hy, AddEquiv.apply_symm_apply]⟩

namespace FinSys

variable {F : FinSys.{w}}

/- Systems without a second block: the values. -/
noncomputable def rEquiv (F : FinSys.{w}) (n : ℕ) : F.M n ≃+ F.On (Fin n ⊕ Fin 0) :=
  F.onEquiv (Equiv.sumEmpty (Fin n) (Fin 0)).symm

/- Systems without a first block: the values. -/
private noncomputable def lEquiv (F : FinSys.{w}) (n : ℕ) : F.M n ≃+ F.On (Fin 0 ⊕ Fin n) :=
  F.onEquiv (Equiv.emptySum (Fin 0) (Fin n)).symm

/- The values of a system agree with those next to an empty second block, naturally. -/
theorem pl_rEquiv {n m : ℕ} (φ : Fin n → Fin m) (x : F.M n) :
    F.pl (Sum.map φ id) (F.rEquiv n x) = F.rEquiv m (F.pull φ x) :=
  F.pl_onEquiv _ _ φ _ (fun _ => rfl) x

private theorem pl_lEquiv {n m : ℕ} (φ : Fin n → Fin m) (x : F.M n) :
    F.pl (Sum.map id φ) (F.lEquiv n x) = F.lEquiv m (F.pull φ x) :=
  F.pl_onEquiv _ _ φ _ (fun _ => rfl) x

/- Alternating cochains correspond to cochains next to an empty second block that alternate in the
first one. -/
theorem rEquiv_mem {n : ℕ} {x : F.M n} : F.rEquiv n x ∈ F.altL n (Fin 0) ↔ x ∈ F.alt n := by
  rw [mem_altL]
  constructor
  · refine fun h => ⟨fun m φ hφ => ?_, fun σ => ?_⟩
    · have h1 := h.1 m φ hφ
      rw [pl_rEquiv] at h1
      exact (map_eq_zero_iff _ (F.rEquiv m).injective).mp h1
    · have h1 := h.2 σ
      rw [pl_rEquiv, ← map_zsmul] at h1
      exact (F.rEquiv n).injective h1
  · refine fun h => ⟨fun m φ hφ => ?_, fun σ => ?_⟩
    · rw [pl_rEquiv, h.1 m φ hφ, map_zero]
    · rw [pl_rEquiv, h.2, map_zsmul]

private theorem mem_altL_zero {T : Type} [Finite T] (x : F.On (Fin 0 ⊕ T)) : x ∈ F.altL 0 T := by
  rw [mem_altL]
  refine ⟨fun m φ hφ => absurd (fun a => a.elim0) hφ, fun σ => ?_⟩
  rw [show (σ : Fin 0 → Fin 0) = id from Subsingleton.elim _ _, Sum.map_id_id, F.pl_id,
    Subsingleton.elim σ 1, Equiv.Perm.sign_one]
  simp

/- **Exactness of the alternating complex.** If the full cochain complex of a system with trace
operators is exact, so is the complex of alternating cochains. -/
theorem exactSeq_alt (hF : ExactSeq F.d) (E : F.TraceOps) : ExactSeq F.altD := by
  have key : ExactSeq fun p => F.colD p 0 := by
    refine exactSeq_first_column (D := fun p q => F.altL p (Fin q)) (del := F.rowD) ?_ ?_ ?_ ?_ ?_
    · exact fun p q x => Subtype.ext ((F.shR (Fin q)).d_d p (x : F.On (Fin p ⊕ Fin q)))
    · exact fun p q x => Subtype.ext (F.shRD_shD p q x)
    · exact fun p q x => Subtype.ext ((F.sh (Fin p)).d_d q (x : F.On (Fin p ⊕ Fin q)))
    · -- the rows
      rintro (_ | p)
      · refine hF.of_equiv (fun q => (F.lEquiv q).trans
          { toFun := fun x => ⟨x, mem_altL_zero x⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl }) fun q x => Subtype.ext ?_
        change F.lEquiv (q + 1) (F.d q x) = F.shD (Fin 0) q (F.lEquiv q x)
        rw [shD_apply, FinSys.d_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, pl_lEquiv]
      · let C := F.shContraction (0 : Fin (p + 1))
        refine ⟨fun x hx => Subtype.ext ?_, fun q x hx => ?_⟩
        · have h := C.h_d_zero (x : F.On (Fin (p + 1) ⊕ Fin 0))
          rw [show (F.sh (Fin (p + 1))).d 0 (x : F.On (Fin (p + 1) ⊕ Fin 0)) = 0 from
            congrArg Subtype.val hx, map_zero] at h
          exact h.symm
        · have h := C.h_d (x : F.On (Fin (p + 1) ⊕ Fin (q + 1)))
          rw [show (F.sh (Fin (p + 1))).d (q + 1) (x : F.On (Fin (p + 1) ⊕ Fin (q + 1))) = 0 from
            congrArg Subtype.val hx, map_zero] at h
          obtain ⟨y, hy⟩ : ∃ y : F.On (Fin (p + 1) ⊕ Fin q), F.shD (Fin (p + 1)) q y = x :=
            ⟨C.h q (x : F.On (Fin (p + 1) ⊕ Fin (q + 1))), (sub_eq_zero.mp h.symm).symm⟩
          refine ⟨⟨E.symm (p + 1) q y, E.symm_mem _⟩, Subtype.ext ?_⟩
          change F.shD (Fin (p + 1)) q (E.symm (p + 1) q y) = x
          rw [E.shD_symm, hy, E.symm_apply]
          exact E.sum _ x.2
    · -- the other columns
      intro q
      let C := F.shRContraction (0 : Fin (q + 1))
      refine ⟨fun x hx => Subtype.ext ?_, fun p x hx => ?_⟩
      · have h := C.h_d_zero (x : F.On (Fin 0 ⊕ Fin (q + 1)))
        rw [show (F.shR (Fin (q + 1))).d 0 (x : F.On (Fin 0 ⊕ Fin (q + 1))) = 0 from
          congrArg Subtype.val hx, map_zero] at h
        exact h.symm
      · have h := C.h_d (x : F.On (Fin (p + 1) ⊕ Fin (q + 1)))
        rw [show (F.shR (Fin (q + 1))).d (p + 1) (x : F.On (Fin (p + 1) ⊕ Fin (q + 1))) = 0 from
          congrArg Subtype.val hx, map_zero] at h
        exact ⟨⟨C.h p (x : F.On (Fin (p + 1) ⊕ Fin (q + 1))), C.h_mem_alt x.2⟩,
          Subtype.ext (sub_eq_zero.mp h.symm).symm⟩
  refine key.of_equiv (fun p =>
    { toFun := fun x => ⟨(F.rEquiv p).symm x, rEquiv_mem.mp (by
        rw [AddEquiv.apply_symm_apply]; exact x.2)⟩
      invFun := fun x => ⟨F.rEquiv p x, rEquiv_mem.mpr x.2⟩
      left_inv := fun x => Subtype.ext ((F.rEquiv p).apply_symm_apply _)
      right_inv := fun x => Subtype.ext ((F.rEquiv p).symm_apply_apply _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }) fun p x => Subtype.ext ?_
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := (F.rEquiv p).surjective x
  change (F.rEquiv (p + 1)).symm (F.shRD (Fin 0) p (F.rEquiv p y)) =
    F.d p ((F.rEquiv p).symm (F.rEquiv p y))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq, shRD_apply, FinSys.d_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, pl_rEquiv]

end FinSys

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end

@[expose] public section

/-! ## Comparison of two boundedness conditions on alternating cochains

Let `A` and `B` be two boundedness conditions on the cochains of a system with trace operators that
satisfy the conditions `Boundedness`: `B` is relative to a first block of indices and `A` is
stronger, both are stable under the trace operators and under certain maps of the system, they agree
for an empty first block, and next to a nonempty second block the complexes of the `B`-bounded
cochains that are alternating in the first block are exact. Then, in positive degrees, every
alternating `B`-bounded cochain with `A`-bounded differential is `A`-bounded, up to the differential
of an alternating `B`-bounded cochain. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

universe w

section Quotient

variable {D : ℕ → Type w} [∀ n, AddCommGroup (D n)] {d : ∀ n, D n →+ D (n + 1)}
  (Z : ∀ n, AddSubgroup (D n)) (hZ : ∀ n, Z n ≤ (Z (n + 1)).comap (d n))

/- Exactness modulo subgroups that the differentials respect. -/
private theorem exactSeq_quotient_iff :
    ExactSeq (fun n => QuotientAddGroup.map (Z n) (Z (n + 1)) (d n) (hZ n)) ↔
      (∀ x : D 0, d 0 x ∈ Z 1 → x ∈ Z 0) ∧
        ∀ n, ∀ x : D (n + 1), d (n + 1) x ∈ Z (n + 2) → ∃ y, d n y - x ∈ Z (n + 1) := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun x hx => ?_, fun n x hx => ?_⟩
    · exact (QuotientAddGroup.eq_zero_iff x).mp
        (h0 (x : D 0 ⧸ Z 0) ((QuotientAddGroup.eq_zero_iff _).mpr hx))
    · obtain ⟨y, hy⟩ := h1 n (x : D (n + 1) ⧸ Z (n + 1)) ((QuotientAddGroup.eq_zero_iff _).mpr hx)
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      refine ⟨y, (QuotientAddGroup.eq_zero_iff _).mp ?_⟩
      rw [QuotientAddGroup.mk_sub]
      exact sub_eq_zero.mpr hy
  · rintro ⟨h0, h1⟩
    refine ⟨fun x hx => ?_, fun n x hx => ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact (QuotientAddGroup.eq_zero_iff x).mpr (h0 x ((QuotientAddGroup.eq_zero_iff _).mp hx))
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨y, hy⟩ := h1 n x ((QuotientAddGroup.eq_zero_iff _).mp hx)
      refine ⟨y, sub_eq_zero.mp ?_⟩
      have h := (QuotientAddGroup.eq_zero_iff (N := Z (n + 1)) _).mpr hy
      rwa [QuotientAddGroup.mk_sub] at h

end Quotient

namespace FinSys

variable (G : FinSys.{w})

/- Two boundedness conditions: `A` for cochains on any finite type, and the weaker `B` relative to
the first of two blocks. -/
structure Boundedness (E : G.TraceOps) where
  /- The bounded cochains on a finite type. -/
  A : ∀ (S : Type) [Finite S], AddSubgroup (G.On S)
  /- The cochains bounded relative to the first block. -/
  B : ∀ p q : ℕ, AddSubgroup (G.On (Fin p ⊕ Fin q))
  A_pl : ∀ {S S' : Type} [Finite S] [Finite S'] (φ : S → S'), ∀ x ∈ A S, G.pl φ x ∈ A S'
  A_le : ∀ p q, A (Fin p ⊕ Fin q) ≤ B p q
  B_zero : ∀ q, B 0 q ≤ A (Fin 0 ⊕ Fin q)
  B_pl : ∀ {p p' q q' : ℕ} (φ : Fin p → Fin p') (ψ : Fin q → Fin q'), ∀ x ∈ B p q,
    G.pl (Sum.map φ ψ) x ∈ B p' q'
  B_contraction : ∀ {p q : ℕ} (s : Fin p), ∀ x ∈ B p (q + 1),
    G.pl (Sum.elim Sum.inl (Fin.cons (Sum.inl s) Sum.inr) : Fin p ⊕ Fin (q + 1) → Fin p ⊕ Fin q) x
      ∈ B p q
  e_A : ∀ {p q : ℕ}, ∀ x ∈ A (Fin p ⊕ Fin q), E.e p q x ∈ A (Fin p ⊕ Fin q)
  e_B : ∀ {p q : ℕ}, ∀ x ∈ B p q, E.e p q x ∈ B p q
  exact : ∀ p q : ℕ, ∀ x ∈ B (p + 1) (q + 1), x ∈ G.altL (p + 1) (Fin (q + 1)) →
    G.shRD (Fin (q + 1)) (p + 1) x = 0 →
      ∃ y ∈ B p (q + 1), y ∈ G.altL p (Fin (q + 1)) ∧ G.shRD (Fin (q + 1)) p y = x

variable {G} {E : G.TraceOps} (H : G.Boundedness E)

namespace Boundedness

private theorem symm_B {p q : ℕ} {x : G.On (Fin p ⊕ Fin q)} (hx : x ∈ H.B p q) :
    E.symm p q x ∈ H.B p q := by
  rw [E.symm_apply]
  exact sum_mem fun σ _ => zsmul_mem (H.B_pl σ id _ (H.e_B _ hx)) _

private theorem symm_A {p q : ℕ} {x : G.On (Fin p ⊕ Fin q)} (hx : x ∈ H.A (Fin p ⊕ Fin q)) :
    E.symm p q x ∈ H.A (Fin p ⊕ Fin q) := by
  rw [E.symm_apply]
  exact sum_mem fun σ _ => zsmul_mem (H.A_pl _ _ (H.e_A _ hx)) _

/- The differential in the second block preserves `B`-bounded cochains. -/
private theorem shD_B {p q : ℕ} {x : G.On (Fin p ⊕ Fin q)} (hx : x ∈ H.B p q) :
    G.shD (Fin p) q x ∈ H.B p (q + 1) := by
  rw [shD_apply]
  exact sum_mem fun i _ => zsmul_mem (H.B_pl id _ _ hx) _

private theorem shD_A {p q : ℕ} {x : G.On (Fin p ⊕ Fin q)} (hx : x ∈ H.A (Fin p ⊕ Fin q)) :
    G.shD (Fin p) q x ∈ H.A (Fin p ⊕ Fin (q + 1)) := by
  rw [shD_apply]
  exact sum_mem fun i _ => zsmul_mem (H.A_pl _ _ hx) _

/- The differential in the first block preserves `B`-bounded cochains. -/
theorem shRD_B {p q : ℕ} {x : G.On (Fin p ⊕ Fin q)} (hx : x ∈ H.B p q) :
    G.shRD (Fin q) p x ∈ H.B (p + 1) q := by
  rw [shRD_apply]
  exact sum_mem fun i _ => zsmul_mem (H.B_pl _ id _ hx) _

private theorem shRD_A {p q : ℕ} {x : G.On (Fin p ⊕ Fin q)} (hx : x ∈ H.A (Fin p ⊕ Fin q)) :
    G.shRD (Fin q) p x ∈ H.A (Fin (p + 1) ⊕ Fin q) := by
  rw [shRD_apply]
  exact sum_mem fun i _ => zsmul_mem (H.A_pl _ _ hx) _

/- The alternating `B`-bounded cochains. -/
noncomputable abbrev BL (p q : ℕ) : AddSubgroup (G.On (Fin p ⊕ Fin q)) := H.B p q ⊓ G.altL p (Fin q)

/- The differentials on alternating `B`-bounded cochains. -/
noncomputable def δB (p q : ℕ) : H.BL p q →+ H.BL (p + 1) q :=
  ((G.shRD (Fin q) p).comp (H.BL p q).subtype).codRestrict _
    fun x => ⟨H.shRD_B x.2.1, G.shRD_mem_altL x.2.2⟩

@[inherit_doc δB]
private noncomputable def delB (p q : ℕ) : H.BL p q →+ H.BL p (q + 1) :=
  ((G.shD (Fin p) q).comp (H.BL p q).subtype).codRestrict _
    fun x => ⟨H.shD_B x.2.1, G.shD_mem_altL x.2.2⟩

/- The `A`-bounded ones among them. -/
noncomputable abbrev ZA (p q : ℕ) : AddSubgroup (H.BL p q) :=
    (H.A (Fin p ⊕ Fin q)).addSubgroupOf (H.BL p q)

private theorem ZA_δ (p q : ℕ) : H.ZA p q ≤ (H.ZA (p + 1) q).comap (H.δB p q) := fun _ hx =>
    H.shRD_A hx

private theorem ZA_del (p q : ℕ) : H.ZA p q ≤ (H.ZA p (q + 1)).comap (H.delB p q) := fun _ hx =>
    H.shD_A hx

/- **Comparison.** Let `A` and `B` satisfy the conditions `Boundedness`. In positive degrees, an
alternating `B`-bounded cochain with `A`-bounded differential is `A`-bounded, up to the differential
of an alternating `B`-bounded cochain. -/
theorem exists_sub_mem (n : ℕ) (x : H.BL (n + 1) 0) (hx : H.δB (n + 1) 0 x ∈ H.ZA (n + 2) 0) :
    ∃ y : H.BL n 0, H.δB n 0 y - x ∈ H.ZA (n + 1) 0 := by
  have key := exactSeq_first_column (D := fun p q => H.BL p q ⧸ H.ZA p q)
    (δ := fun p q => QuotientAddGroup.map _ _ (H.δB p q) (H.ZA_δ p q))
    (del := fun p q => QuotientAddGroup.map _ _ (H.delB p q) (H.ZA_del p q)) ?_ ?_ ?_ ?_ ?_
  · exact ((exactSeq_quotient_iff (fun p => H.ZA p 0) fun p => H.ZA_δ p 0).mp key).2 n x hx
  · intro p q x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
    rw [show H.δB (p + 1) q (H.δB p q x) = 0 from
      Subtype.ext ((G.shR (Fin q)).d_d p (x : G.On (Fin p ⊕ Fin q)))]
    exact zero_mem _
  · intro p q x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg (QuotientAddGroup.mk (s := H.ZA (p + 1) (q + 1)))
      (Subtype.ext (G.shRD_shD p q x) : H.δB p (q + 1) (H.delB p q x) =
          H.delB (p + 1) q (H.δB p q x))
  · intro p q x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
    rw [show H.delB p (q + 1) (H.delB p q x) = 0 from
      Subtype.ext ((G.sh (Fin p)).d_d q (x : G.On (Fin p ⊕ Fin q)))]
    exact zero_mem _
  · -- the rows
    intro p
    refine (exactSeq_quotient_iff (fun q => H.ZA p q) fun q => H.ZA_del p q).mpr ?_
    rcases p with _ | p
    · exact ⟨fun x _ => H.B_zero _ x.2.1, fun q x _ => ⟨0, by
        rw [map_zero, zero_sub]; exact neg_mem (H.B_zero _ x.2.1)⟩⟩
    · let C := G.shContraction (0 : Fin (p + 1))
      refine ⟨fun x hx => ?_, fun q x hx => ?_⟩
      · have h := C.h_d_zero (x : G.On (Fin (p + 1) ⊕ Fin 0))
        have h' : G.pl _ (G.shD (Fin (p + 1)) 0 x) = (x : G.On (Fin (p + 1) ⊕ Fin 0)) := h
        change (x : G.On (Fin (p + 1) ⊕ Fin 0)) ∈ H.A _
        rw [← h']
        exact H.A_pl _ _ hx
      · obtain ⟨y, a, hy, ha, e⟩ : ∃ y a, y ∈ H.B (p + 1) q ∧ a ∈ H.A (Fin (p + 1) ⊕ Fin (q + 1)) ∧
            G.shD (Fin (p + 1)) q y = (x : G.On (Fin (p + 1) ⊕ Fin (q + 1))) - a := by
          have h := C.h_d (x : G.On (Fin (p + 1) ⊕ Fin (q + 1)))
          exact ⟨_, _, H.B_contraction 0 _ x.2.1, H.A_pl _ _ hx, by
            exact eq_sub_of_add_eq' ((eq_sub_iff_add_eq.mp h) :)⟩
        refine ⟨⟨E.symm (p + 1) q y, H.symm_B hy, E.symm_mem _⟩, ?_⟩
        change G.shD (Fin (p + 1)) q (E.symm (p + 1) q y) - x ∈ H.A _
        rw [E.shD_symm, e, map_sub, show E.symm (p + 1) (q + 1) x = x from
          (E.symm_apply _).trans (E.sum _ x.2.2), sub_sub_cancel_left]
        exact neg_mem (H.symm_A ha)
  · -- the other columns
    intro q
    refine (exactSeq_quotient_iff (fun p => H.ZA p (q + 1)) fun p => H.ZA_δ p (q + 1)).mpr
      ⟨fun x _ => H.B_zero _ x.2.1, fun p x hx => ?_⟩
    let C := G.shRContraction (0 : Fin (q + 1))
    -- the `A`-bounded differential is the differential of an `A`-bounded cochain
    obtain ⟨v, hv, hv', e⟩ : ∃ v ∈ H.A (Fin (p + 1) ⊕ Fin (q + 1)),
        v ∈ G.altL (p + 1) (Fin (q + 1)) ∧
          G.shRD (Fin (q + 1)) (p + 1) v = G.shRD (Fin (q + 1)) (p + 1) x := by
      have h := C.h_d (G.shRD (Fin (q + 1)) (p + 1) x)
      have h0 : (G.shR (Fin (q + 1))).d (p + 2) (G.shRD (Fin (q + 1)) (p + 1) x) = 0 :=
        (G.shR (Fin (q + 1))).d_d (p + 1) (x : G.On (Fin (p + 1) ⊕ Fin (q + 1)))
      rw [h0, map_zero] at h
      exact ⟨_, H.A_pl _ _ hx, C.h_mem_alt (G.shRD_mem_altL x.2.2), (sub_eq_zero.mp h.symm).symm⟩
    obtain ⟨y, hy, hy', e'⟩ := H.exact p q (x - v) (sub_mem x.2.1 (H.A_le _ _ hv))
      (sub_mem x.2.2 hv') (by rw [map_sub, e, sub_self])
    refine ⟨⟨y, hy, hy'⟩, ?_⟩
    change G.shRD (Fin (q + 1)) p y - x ∈ H.A _
    rw [e', sub_sub_cancel_left]
    exact neg_mem hv

end Boundedness

end FinSys

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end

@[expose] public section

/-! ## Alternating chains of a set

For a module `Q` and a set `T`, the alternating chains `Λ n` are the finitely supported functions
from `Fin n → T` to `Q`, modulo tuples with a repeated entry and the sign rule. Their linear maps to
a module `N` are the alternating functions of `n` elements of `T` with values in the linear maps
from `Q` to `N`. If `T` has an element, the augmented complex of alternating chains is
contractible. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

/- The system of functions of `n` elements of a set. -/
def funSys (T : Type*) (N : Type*) [AddCommGroup N] : FinSys where
  M n := (Fin n → T) → N
  pull φ :=
    { toFun := fun f t => f (t ∘ φ)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  pull_id _ := rfl
  pull_pull _ _ _ := rfl

section Module

variable (a : Prop) (R : Type*) [Ring R] (n : ℕ) (T : Type*) (Q : Type*) [AddCommGroup Q]
    [Module R Q]

/- The relations between alternating chains. If `a` does not hold, there are no relations. -/
noncomputable def altRel : Submodule R ((Fin n → T) →₀ Q) :=
  Submodule.span R ({x | a ∧ ∃ (m : ℕ) (φ : Fin n → Fin m) (t : Fin m → T) (q : Q),
    ¬ Function.Injective φ ∧ x = Finsupp.single (t ∘ φ) q} ∪
      {x | a ∧ ∃ (σ : Equiv.Perm (Fin n)) (t : Fin n → T) (q : Q),
        x = Finsupp.single (t ∘ σ) q - (Equiv.Perm.sign σ : ℤ) • Finsupp.single t q})

/- The alternating chains, or all chains if `a` does not hold. -/
abbrev AltChain := ((Fin n → T) →₀ Q) ⧸ altRel a R n T Q

variable {n T Q}

/- The chain of a tuple. -/
noncomputable def tup (t : Fin n → T) : Q →ₗ[R] AltChain a R n T Q :=
  (altRel a R n T Q).mkQ ∘ₗ Finsupp.lsingle t

/- If `a` holds, the chain of a tuple is an alternating function of the tuple. -/
theorem tup_mem_alt (ha : a) (q : Q) : (fun t => tup a R t q : (Fin n → T) → AltChain a R n T Q) ∈
    (funSys T (AltChain a R n T Q)).alt n := by
  refine ⟨fun m φ hφ => funext fun t => ?_, fun σ => funext fun t => ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inl ⟨ha, m, φ, t, q, hφ, rfl⟩))
  · exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span (Or.inr ⟨ha, σ, t, q, rfl⟩))

variable {a}

variable {R}

/- Additive maps from alternating chains are determined by the chains of tuples. -/
theorem altChain_ext {N : Type*} [AddCommGroup N] {f g : AltChain a R n T Q →+ N}
    (h : ∀ t q, f (tup a R t q) = g (tup a R t q)) : f = g := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction x using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  | add x y hx hy => rw [Submodule.Quotient.mk_add, map_add, map_add, hx, hy]
  | single t q => exact h t q

/- A family of semilinear maps that is alternating in the tuple defines a map of the alternating
chains. -/
noncomputable def altLift {S : Type*} [Ring S] {ρ : R →+* S} {N : Type*} [AddCommGroup N]
    [Module S N] (f : (Fin n → T) → Q →ₛₗ[ρ] N)
    (hf : a → ∀ q, (fun t => f t q) ∈ (funSys T N).alt n) : AltChain a R n T Q →ₛₗ[ρ] N :=
  (altRel a R n T Q).liftQ
    { toFun := Finsupp.liftAddHom fun t => (f t).toAddMonoidHom
      map_add' := map_add _
      map_smul' := fun r x => by
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
        | single t q => simp } (Submodule.span_le.mpr (by
      rintro x (⟨ha, m, φ, t, q, hφ, rfl⟩ | ⟨ha, σ, t, q, rfl⟩)
      · change Finsupp.liftAddHom (fun t => (f t).toAddMonoidHom) _ = 0
        rw [Finsupp.liftAddHom_apply_single]
        exact congrFun ((hf ha q).1 m φ hφ) t
      · change Finsupp.liftAddHom (fun t => (f t).toAddMonoidHom) _ = 0
        rw [map_sub, map_zsmul, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
          sub_eq_zero]
        exact congrFun ((hf ha q).2 σ) t))

/- The map defined by an alternating family, on the chain of a tuple. -/
theorem altLift_tup {S : Type*} [Ring S] {ρ : R →+* S} {N : Type*} [AddCommGroup N]
    [Module S N] (f : (Fin n → T) → Q →ₛₗ[ρ] N)
    (hf : a → ∀ q, (fun t => f t q) ∈ (funSys T N).alt n) (t : Fin n → T) (q : Q) :
    altLift f hf (tup a R t q) = f t q :=
  Finsupp.liftAddHom_apply_single _ _ _

end Module

section Differential

variable {a : Prop} {R : Type*} [Ring R] {T : Type*} {Q : Type*} [AddCommGroup Q] [Module R Q]

/- The differential of the system of functions. -/
private theorem funSys_d {N : Type*} [AddCommGroup N] {n : ℕ} (f : (Fin n → T) → N) :
    (funSys T N).d n f = fun t : Fin (n + 1) → T =>
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f (t ∘ i.succAbove) := by
  refine ((funSys T N).d_apply n f).trans (funext fun t => ?_)
  exact Finset.sum_apply t _ fun i : Fin (n + 1) =>
    ((-1 : ℤ) ^ (i : ℕ) • (funSys T N).pull i.succAbove f : (Fin (n + 1) → T) → N)

private theorem sum_mem_alt {N : Type*} [AddCommGroup N] {n : ℕ} {f : (Fin n → T) → N}
    (hf : f ∈ (funSys T N).alt n) : (fun t : Fin (n + 1) → T =>
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f (t ∘ i.succAbove)) ∈ (funSys T N).alt (n + 1) :=
  funSys_d f ▸ d_mem_alt hf

/- The differential of the alternating chains. -/
noncomputable def altD (n : ℕ) : AltChain a R (n + 1) T Q →ₗ[R] AltChain a R n T Q :=
  altLift (fun t => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • tup a R (t ∘ i.succAbove))
      fun ha q => by
    have h := sum_mem_alt (tup_mem_alt (n := n) (T := T) a R ha q)
    have e : (fun t : Fin (n + 1) → T => (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        tup a R (t ∘ i.succAbove)) q) = fun t : Fin (n + 1) → T => ∑ i : Fin (n + 1),
          (-1 : ℤ) ^ (i : ℕ) • (tup a R (t ∘ i.succAbove) q : AltChain a R n T Q) :=
      funext fun t => LinearMap.sum_apply _ _ _
    rw [e]; exact h

/- The differential on the chain of a tuple. -/
theorem altD_tup (n : ℕ) (t : Fin (n + 1) → T) (q : Q) : altD n (tup a R t q) =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • tup a R (t ∘ i.succAbove) q := by
  rw [altD, altLift_tup, LinearMap.sum_apply]; rfl

/- The differential squares to zero. -/
theorem altD_altD (n : ℕ) (x : AltChain a R (n + 2) T Q) : altD n (altD (n + 1) x) = 0 := by
  have h : ((altD n ∘ₗ altD (n + 1) : AltChain a R (n + 2) T Q →ₗ[R] AltChain a R n T Q) :
      AltChain a R (n + 2) T Q →+ AltChain a R n T Q) = 0 := altChain_ext fun t q => by
    have h1 := congrFun ((funSys T (AltChain a R n T Q)).d_d n fun t => tup a R t q) t
    rw [funSys_d, funSys_d] at h1
    change altD n (altD (n + 1) (tup a R t q)) = 0
    rw [altD_tup, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [map_zsmul, altD_tup]
  exact DFunLike.congr_fun h x

/- The contraction of the alternating chains given by an element of the set. -/
noncomputable def altH (t₀ : T) (n : ℕ) : AltChain a R n T Q →ₗ[R] AltChain a R (n + 1) T Q :=
  altLift (fun t => tup a R (Fin.cons t₀ t : Fin (n + 1) → T)) fun ha q => by
    have h := tup_mem_alt (n := n + 1) (T := T) a R ha q
    refine ⟨fun m φ hφ => funext fun t => ?_, fun σ => funext fun t => ?_⟩
    · -- extend the map by a new first index
      let φ' : Fin (n + 1) → Fin (m + 1) := Fin.cons 0 fun i => (φ i).succ
      have hφ' : ¬ Function.Injective φ' := fun h' => hφ fun a b hab => by
        have : φ' a.succ = φ' b.succ := by simp [φ', hab]
        exact Fin.succ_injective _ (h' this)
      have h1 := congrFun (h.1 (m + 1) φ' hφ') (Fin.cons t₀ t)
      have e : (Fin.cons t₀ t : Fin (m + 1) → T) ∘ φ' = Fin.cons t₀ (t ∘ φ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [φ']
      change tup a R ((Fin.cons t₀ t : Fin (m + 1) → T) ∘ φ') q = 0 at h1
      rw [e] at h1
      exact h1
    · let σ' : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, σ)
      have h1 := congrFun (h.2 σ') (Fin.cons t₀ t)
      have e : (Fin.cons t₀ t : Fin (n + 1) → T) ∘ σ' = Fin.cons t₀ (t ∘ σ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [σ']
      change tup a R ((Fin.cons t₀ t : Fin (n + 1) → T) ∘ σ') q =
        (Equiv.Perm.sign σ' : ℤ) • tup a R (Fin.cons t₀ t : Fin (n + 1) → T) q at h1
      rw [e, Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul] at h1
      exact h1

/- The contraction on the chain of a tuple. -/
theorem altH_tup (t₀ : T) (n : ℕ) (t : Fin n → T) (q : Q) :
    altH t₀ n (tup a R t q) = tup a R (Fin.cons t₀ t : Fin (n + 1) → T) q := altLift_tup _ _ _ _

/- The contraction in the lowest degree. -/
theorem altD_altH_zero (t₀ : T) (x : AltChain a R 0 T Q) : altD 0 (altH t₀ 0 x) = x := by
  have h : ((altD 0 ∘ₗ altH t₀ 0 : AltChain a R 0 T Q →ₗ[R] AltChain a R 0 T Q) :
      AltChain a R 0 T Q →+ AltChain a R 0 T Q) = AddMonoidHom.id _ := altChain_ext fun t q => by
    change altD 0 (altH t₀ 0 (tup a R t q)) = tup a R t q
    rw [altH_tup, altD_tup, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
    congr 1
  exact DFunLike.congr_fun h x

/- **The contraction of the alternating chains** that an element `t₀` of the set gives, in positive
degrees. -/
theorem altD_altH (t₀ : T) (n : ℕ) (x : AltChain a R (n + 1) T Q) :
    altD (n + 1) (altH t₀ (n + 1) x) + altH t₀ n (altD n x) = x := by
  have h : ((altD (n + 1) ∘ₗ altH t₀ (n + 1) + altH t₀ n ∘ₗ altD n :
      AltChain a R (n + 1) T Q →ₗ[R] AltChain a R (n + 1) T Q) :
        AltChain a R (n + 1) T Q →+ AltChain a R (n + 1) T Q) = AddMonoidHom.id _ :=
    altChain_ext fun t q => by
      change altD (n + 1) (altH t₀ (n + 1) (tup a R t q)) + altH t₀ n (altD n (tup a R t q)) =
        tup a R t q
      rw [altH_tup, altD_tup, altD_tup, Fin.sum_univ_succ, map_sum, add_assoc,
        ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i _ => ?_, add_zero, Fin.val_zero,
          pow_zero,
        one_smul]
      · congr 1
      · rw [map_zsmul, altH_tup, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
        have e : (Fin.cons t₀ t : Fin (n + 2) → T) ∘ (i.succ).succAbove =
            Fin.cons t₀ (t ∘ i.succAbove) := by
          funext l
          refine Fin.cases ?_ (fun l => ?_) l <;> simp
        rw [e, neg_add_cancel]
  exact DFunLike.congr_fun h x

end Differential

section Functoriality

variable {a : Prop} {R S : Type*} [Ring R] [Ring S] {ρ : R →+* S} {T T' : Type*} {Q Q' : Type*}
  [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module S Q']

/- The map of alternating chains induced by a map of sets and a semilinear map of modules. -/
noncomputable def altMap (n : ℕ) (g : T → T') (f : Q →ₛₗ[ρ] Q') :
    AltChain a R n T Q →ₛₗ[ρ] AltChain a S n T' Q' :=
  altLift (fun t => (tup a S (g ∘ t)).comp f) fun ha q => by
    have h := tup_mem_alt (n := n) (T := T') a S ha (f q)
    exact ⟨fun m φ hφ => funext fun t => congrFun (h.1 m φ hφ) (g ∘ t),
      fun σ => funext fun t => congrFun (h.2 σ) (g ∘ t)⟩

/- The induced map on the chain of a tuple. -/
theorem altMap_tup {n : ℕ} (g : T → T') (f : Q →ₛₗ[ρ] Q') (t : Fin n → T) (q : Q) :
    altMap n g f (tup a R t q) = tup a S (g ∘ t) (f q) := altLift_tup _ _ _ _

/- The induced maps commute with the differentials. -/
theorem altD_altMap {n : ℕ} (g : T → T') (f : Q →ₛₗ[ρ] Q') (x : AltChain a R (n + 1) T Q) :
    altD n (altMap (n + 1) g f x) = altMap n g f (altD n x) := by
  have h : ((altD n : AltChain a S (n + 1) T' Q' →ₗ[S] AltChain a S n T' Q').toAddMonoidHom.comp
      (altMap (n + 1) g f).toAddMonoidHom) =
        (altMap n g f).toAddMonoidHom.comp
          (altD n : AltChain a R (n + 1) T Q →ₗ[R] AltChain a R n T Q).toAddMonoidHom :=
    altChain_ext fun t q => by
      change altD n (altMap (n + 1) g f (tup a R t q)) = altMap n g f (altD n (tup a R t q))
      rw [altMap_tup, altD_tup, altD_tup, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, altMap_tup]; rfl
  exact DFunLike.congr_fun h x

end Functoriality

section Functorial

variable {a : Prop}

/- The identity maps induce the identity of the alternating chains. -/
theorem altMap_id {R : Type*} [Ring R] {T : Type*} {Q : Type*} [AddCommGroup Q] [Module R Q]
    {n : ℕ} {ρ : R →+* R} (g : T → T) (hg : ∀ t, g t = t) (f : Q →ₛₗ[ρ] Q) (hf : ∀ q, f q = q)
    (x : AltChain a R n T Q) : altMap n g f x = x := by
  have h : (altMap n g f).toAddMonoidHom = AddMonoidHom.id _ := altChain_ext fun t q => by
    change altMap n g f (tup a R t q) = tup a R t q
    rw [altMap_tup, hf, show g ∘ t = t from funext fun i => hg _]
  exact DFunLike.congr_fun h x

/- The induced maps of alternating chains are functorial. -/
theorem altMap_altMap {R₁ R₂ R₃ : Type*} [Ring R₁] [Ring R₂] [Ring R₃] {T₁ T₂ T₃ : Type*}
    {Q₁ Q₂ Q₃ : Type*} [AddCommGroup Q₁] [Module R₁ Q₁] [AddCommGroup Q₂] [Module R₂ Q₂]
    [AddCommGroup Q₃] [Module R₃ Q₃] {ρ : R₁ →+* R₂} {ρ' : R₂ →+* R₃} {ρ'' : R₁ →+* R₃} {n : ℕ}
    (g : T₁ → T₂) (g' : T₂ → T₃) (g'' : T₁ → T₃) (hg : ∀ t, g'' t = g' (g t)) (f : Q₁ →ₛₗ[ρ] Q₂)
    (f' : Q₂ →ₛₗ[ρ'] Q₃) (f'' : Q₁ →ₛₗ[ρ''] Q₃) (hf : ∀ q, f'' q = f' (f q))
    (x : AltChain a R₁ n T₁ Q₁) : altMap n g'' f'' x = altMap n g' f' (altMap n g f x) := by
  have h : (altMap n g'' f'').toAddMonoidHom =
      (altMap n g' f').toAddMonoidHom.comp (altMap n g f).toAddMonoidHom :=
    altChain_ext fun t q => by
      change altMap n g'' f'' (tup a R₁ t q) = altMap n g' f' (altMap n g f (tup a R₁ t q))
      rw [altMap_tup, altMap_tup, altMap_tup, hf, show g'' ∘ t = g' ∘ g ∘ t from funext fun i =>
        hg _]
  exact DFunLike.congr_fun h x

end Functorial

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end
