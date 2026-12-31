/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.IntermediateStructure
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# **Canonical intermediates and positive steady-state fibers**

For each class complex $y$, choose a reversible dead end with forward rate
$\beta_y=\sum_i\mu_{iy}$ and backward rate $1$. Although several core complexes can feed
one intermediate, their values agree for every conservation law. Therefore this choice
matches the entire steady-state fiber, including degenerate points. For a smaller class
some required $\beta_y$ vanish: only nondegenerate roots persist under the positive
perturbation that supplies the missing dead ends.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 4–5)][feliu2013simplifying] (not read; unverified).
The strict-subclass statement here counts only nondegenerate states.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.IntermediatePersistence

open Finset Matrix IntermediateKinetics IntermediateStructure
open Domains.Biology.Dynamics.ComplexDetailedBalance (monomial monomial_eq_prod)
open scoped Topology

variable {S C I : Type*}

/-- **Class complexes.** A complex $y$ contains a species present in some conservation law
and directly produces an intermediate: some $Y_{ys}>0$ and $w_s\ne0$ for a core law $w$,
and some $B_{iy}>0$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 4)][feliu2013simplifying] (not read; unverified). -/
def ClassComplex [Fintype S] (Y : C → S → ℕ) (r : C → C → Prop) (B : Matrix I C ℝ) (y : C) :
    Prop := (∃ s, Y y s ≠ 0 ∧ ∃ w : laws Y r, w.val s ≠ 0) ∧ ∃ i, 0 < B i y

/-- **Canonical binding coefficient.** For class complexes, $\beta_y=\sum_i\mu_{iy}$;
elsewhere $\beta_y=0$ denotes absence of a dead end, not a zero rate on a present edge.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 4)][feliu2013simplifying] (not read; unverified). -/
noncomputable def binding [Fintype I] (P : C → Prop) (M : Matrix I C ℝ) (y : C) : ℝ := by
  classical
  exact if P y then ∑ i, M i y else 0

private theorem direct_of_mu_pos [Fintype C] [Fintype I] [DecidableEq I]
    {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ} (hb : ∀ i y, 0 ≤ B i y)
    (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j) (he : Exits D H) {i : I} {y : C}
    (hp : 0 < mu B D H i y) : ∃ j, 0 < B j y := by
  obtain ⟨j, hj, _⟩ := (mu_pos_iff (i := i) (y := y) hb hd hh he).mp hp
  exact ⟨j, hj⟩

/-- **Strictly positive canonical rates on the exact class.** On each class complex,
$\beta_y=\sum_i\mu_{iy}>0$; no perturbation is necessary.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 4)][feliu2013simplifying] (not read; unverified). -/
theorem binding_pos_iff [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] {Y : C → S → ℕ}
    {r : C → C → Prop} {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) {y : C} :
    0 < binding (ClassComplex Y r B) (mu B D H) y ↔ ClassComplex Y r B y := by
  classical
  by_cases hy : ClassComplex Y r B y
  · obtain ⟨i, hi⟩ := hy.2
    have hpos := (mu_pos_iff (i := i) (y := y) hb hd hh he).mpr ⟨i, hi, .refl⟩
    simp only [binding, hy, ite_true, iff_true]
    exact sum_pos' (fun j _ => mu_nonneg hb hd hh he j y) ⟨i, mem_univ _, hpos⟩
  · simp [binding, hy]

private theorem value_participates [Fintype S] {Y : C → S → ℕ} {r : C → C → Prop} {y : C}
    (w : laws Y r) (hw : value Y w y ≠ 0) : ∃ s, Y y s ≠ 0 ∧ ∃ t : laws Y r, t.val s ≠ 0 := by
  by_contra! hn
  apply hw
  apply sum_eq_zero
  intro s _
  by_cases h : Y y s = 0
  · simp [h]
  · simp [hn s h w]

/-- **Collapse of every conserved intermediate total.** For every core law $w$ and every
monomial vector $m$, the contribution $\sum_i P(w,z(i))(\mu m)_i$ equals
$\sum_y P(w,y)\beta_y m_y$. This also holds for signed laws and complexes with several inputs.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 3–4)][feliu2013simplifying] (not read; unverified). -/
theorem totals_collapse [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] (Y : C → S → ℕ)
    (K : Matrix C C ℝ) {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) (w : laws Y (collapsed K B D H)) (m : C → ℝ) :
    ∑ i, value Y w (outlet he i) * (mu B D H *ᵥ m) i =
      ∑ y, value Y w y * binding (ClassComplex Y (collapsed K B D H) B) (mu B D H) y * m y := by
  classical
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have hterm (i : I) : value Y w (outlet he i) * (mu B D H i y * m y) =
      value Y w y * (mu B D H i y * m y) := by
    rcases (mu_nonneg hb hd hh he i y).eq_or_lt with h | h
    · simp [← h]
    · rw [input_value he w ((mu_pos_iff (i := i) (y := y) hb hd hh he).mp h)]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
  by_cases hw : value Y w y = 0
  · simp [hw]
  by_cases hy : ClassComplex Y (collapsed K B D H) B y
  · simp [binding, hy]
  have hzero (i : I) : mu B D H i y = 0 := by
    apply le_antisymm _ (mu_nonneg hb hd hh he i y)
    exact le_of_not_gt fun hp => hy ⟨value_participates w hw, direct_of_mu_pos hb hd hh he hp⟩
  simp [binding, hy, hzero]

/-- **Positive extension steady-state fiber.** Fix the conserved values $T_w$ for all core
laws. An extension state belongs to this fiber precisely when $(c,u)>0$, both velocity blocks
vanish, and $w\cdot c+\sum_i P(w,z(i))u_i=T_w$ for every law $w$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 3–4)][feliu2013simplifying] (not read; unverified). -/
def extensionFiber [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] (Y : C → S → ℕ)
    (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ)
    (he : Exits D H) (T : laws Y (collapsed K B D H) → ℝ) : Set ((S → ℝ) × (I → ℝ)) :=
  {x | (∀ s, 0 < x.1 s) ∧ (∀ i, 0 < x.2 i) ∧
    (extensionCoreField Y K B D x.1 x.2 = 0 ∧ B *ᵥ (monomial x.1 ∘ Y) - loss D H *ᵥ x.2 = 0) ∧
    ∀ w : laws Y (collapsed K B D H), w.val ⬝ᵥ x.1 + ∑ i, value Y w (outlet he i) * x.2 i = T w}

/-- **Canonical fiber in core coordinates.** Give each active dead end forward rate $a_y>0$
and backward rate $1$. Its stationary concentration is $a_y c^y$; inactive complexes have
$a_y=0$ and no extra species. The core velocity is unchanged, and the conserved equations read
$w\cdot c+\sum_y P(w,y)a_y c^y=T_w$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 4)][feliu2013simplifying] (not read; unverified). -/
def canonicalFiber [Fintype S] [Fintype C] (Y : C → S → ℕ) (r : C → C → Prop)
    (k : Matrix C C ℝ) (a : C → ℝ) (T : laws Y r → ℝ) : Set (S → ℝ) :=
  {c | (∀ s, 0 < c s) ∧ speciesFlux Y (drift k (monomial c ∘ Y)) = 0 ∧
    ∀ w : laws Y r, w.val ⬝ᵥ c + ∑ y, value Y w y * a y * (monomial c ∘ Y) y = T w}

/-- **Exact-class steady-state bijection.** The whole positive steady-state fiber of an
extension is in bijection with the canonical fiber at $\tau=K+D\mu$ and $a_y=\beta_y$.
Projection keeps $c$ and its inverse supplies $u=\mu m(c)$. Degenerate points are included.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 4)][feliu2013simplifying] (not read; unverified). -/
noncomputable def canonicalEquiv [Fintype S] [Fintype C] [Fintype I] [DecidableEq I]
    (Y : C → S → ℕ) (K : Matrix C C ℝ) {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H) (T : laws Y (collapsed K B D H) → ℝ) :
    extensionFiber Y K B D H he T ≃ canonicalFiber Y (collapsed K B D H) (effective K B D H)
      (binding (ClassComplex Y (collapsed K B D H) B) (mu B D H)) T where
  toFun x := ⟨x.val.1, by
    obtain ⟨hc, _, hs, ht⟩ := x.property
    obtain ⟨hcore, hu⟩ := (steady_iff (Y := Y) (K := K) (B := B) hd hh he).mp hs
    refine ⟨hc, hcore, fun w => ?_⟩
    rw [← totals_collapse Y K hb hd hh he, ← hu]
    exact ht w⟩
  invFun x := ⟨(x.val, mu B D H *ᵥ (monomial x.val ∘ Y)), by
    obtain ⟨hc, hs, ht⟩ := x.property
    refine ⟨hc, fun i => ?_, (steady_iff (Y := Y) (K := K) (B := B) hd hh he).mpr ⟨hs, rfl⟩,
      fun w => ?_⟩
    · have hm (y : C) : 0 < (monomial x.val ∘ Y) y := prod_pos fun s _ => pow_pos (hc s) _
      obtain ⟨y, hy⟩ := hin i
      exact sum_pos' (fun z _ => mul_nonneg (mu_nonneg hb hd hh he i z) (hm z).le)
        ⟨y, mem_univ _, mul_pos ((mu_pos_iff (i := i) (y := y) hb hd hh he).mpr hy) (hm y)⟩
    · exact (totals_collapse Y K hb hd hh he w _).symm ▸ ht w⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl ((steady_iff (Y := Y) (K := K) (B := B) hd hh he).mp x.property.2.2.1).2.symm
  right_inv _ := rfl

/-- **At most a finite number of distinct points.** A set $E$ has at most $N$ points if and
only if there is no injection from $\{0,\ldots,N\}$ to $E$. This also handles infinite fibers.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Corollary 1)][feliu2013simplifying] (not read; unverified).
Derived here. -/
def AtMost {X : Type*} (n : ℕ) (E : Set X) : Prop := ¬ Nonempty (Fin (n + 1) ↪ E)

/-- **Upper bound within the exact class.** Write $\mathcal C_Q(k,a,T)$ for the canonical
positive steady-state fiber of class $Q$ and $\mathcal E_Q(\kappa,T)$ for the extension fiber.
For an extension with exactly the class complexes $Q$, the bound is
$$
\bigl(\forall (k,a)\text{ admissible},\ \forall T,\ |\mathcal C_Q(k,a,T)|\le N\bigr)
\implies \forall T,\ |\mathcal E_Q(\kappa,T)|\le N.
$$
Present reactions have strictly positive rates, and $a_y>0$ exactly on $Q$.
The bound counts degenerate states as well.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Corollary 1)][feliu2013simplifying] (not read; unverified).
This comparison is for the exact class. -/
theorem upper_same_class [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] (Y : C → S → ℕ)
    {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hk : ∀ z y, 0 ≤ K z y) (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i)
    (hh : ∀ i j, 0 ≤ H i j) (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H)
    (n : ℕ) (hbound : ∀ k : Matrix C C ℝ, (∀ z y, 0 ≤ k z y) →
      (∀ y z, 0 < k z y ↔ collapsed K B D H y z) → ∀ a : C → ℝ, (∀ y, 0 ≤ a y) →
      (∀ y, 0 < a y ↔ ClassComplex Y (collapsed K B D H) B y) →
      ∀ T, AtMost n (canonicalFiber Y (collapsed K B D H) k a T))
    (T : laws Y (collapsed K B D H) → ℝ) : AtMost n (extensionFiber Y K B D H he T) := by
  rintro ⟨f⟩
  refine hbound (effective K B D H) (fun z y => add_nonneg (hk z y) ?_)
    (fun _ _ => effective_pos_iff hk hb hd hh he) _ (fun y => ?_)
    (fun _ => binding_pos_iff hb hd hh he) T
    ⟨f.trans (canonicalEquiv Y K hb hd hh hin he T).toEmbedding⟩
  · exact sum_nonneg fun i _ => mul_nonneg (hd z i) (mu_nonneg hb hd hh he i y)
  · classical
    unfold binding
    split_ifs <;> first | exact le_rfl | exact sum_nonneg fun i _ => mu_nonneg hb hd hh he i y

/-- **Directions invisible to all conserved amounts.** A displacement $v$ lies in this
subspace precisely when $w\cdot v=0$ for every conservation law $w$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2 and 5)][feliu2013simplifying] (not read; unverified). -/
def directions [Fintype S] (Y : C → S → ℕ) (r : C → C → Prop) : Submodule ℝ (S → ℝ) where
  carrier := {v | ∀ w : laws Y r, w.val ⬝ᵥ v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv w
    rw [dotProduct_add, hu w, hv w, add_zero]
  smul_mem' := by
    intro a v hv w
    rw [dotProduct_smul, hv w, smul_zero]

private theorem annihilates_iff [Fintype S] [DecidableEq S] {Y : C → S → ℕ} {r : C → C → Prop}
    {w : S → ℝ} : dotProductEquiv ℝ S w ∈ (network Y r).stoichiometricSubspace.dualAnnihilator ↔
      w ∈ laws Y r := by
  have hedge (a b : C) : w ⬝ᵥ (fun s => (Y b s : ℝ) - Y a s) = value Y w b - value Y w a := by
    simp [dotProduct, value, mul_sub, sum_sub_distrib]
  constructor
  · intro h a b hab
    have hz := (Submodule.mem_dualAnnihilator _).mp h _
      (Submodule.subset_span (Set.mem_range_self (⟨(a, b), hab⟩ : {e : C × C // r e.1 e.2})))
    change w ⬝ᵥ (fun s => (Y b s : ℝ) - Y a s) = 0 at hz
    exact (sub_eq_zero.mp ((hedge a b).symm.trans hz)).symm
  · intro hw
    apply (Submodule.mem_dualAnnihilator _).mpr
    change (network Y r).stoichiometricSubspace ≤ LinearMap.ker (dotProductEquiv ℝ S w)
    apply Submodule.span_le.mpr
    rintro v ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
    change w ⬝ᵥ (fun s => (Y b s : ℝ) - Y a s) = 0
    rw [hedge, hw a b hab, sub_self]

/-- **Compatibility directions are exactly the stoichiometric subspace.** The common kernel
of all conservation laws equals $\operatorname{span}\{Y_b-Y_a:a\to b\}$, so the conserved totals
specify a single compatibility class, not a union of such classes.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
theorem directions_eq [Fintype S] (Y : C → S → ℕ) (r : C → C → Prop) :
    directions Y r = (network Y r).stoichiometricSubspace := by
  classical
  ext v
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
    (network Y r).stoichiometricSubspace v]
  constructor
  · intro hv f hf
    obtain ⟨w, rfl⟩ := (dotProductEquiv ℝ S).surjective f
    exact hv ⟨w, (annihilates_iff (Y := Y) (r := r)).mp hf⟩
  · intro hv w
    exact hv _ ((annihilates_iff (Y := Y) (r := r)).mpr w.property)

private theorem dot_flux [Fintype S] [Fintype C] (Y : C → S → ℕ) (w : S → ℝ) (v : C → ℝ) :
    w ⬝ᵥ speciesFlux Y v = ∑ y, value Y w y * v y := by
  simp only [dotProduct, speciesFlux, value, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact sum_comm

private theorem velocity_direction [Fintype S] [Fintype C] (Y : C → S → ℕ) (r : C → C → Prop)
    (k : Matrix C C ℝ) (hk : ∀ y z, k z y ≠ 0 → r y z) (m : C → ℝ) :
    speciesFlux Y (drift k m) ∈ directions Y r := by
  intro w
  rw [dot_flux]
  simp only [drift, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, sub_eq_zero,
    Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  by_cases h : k z y = 0
  · simp [h]
  · rw [w.property y z (hk y z h)]

/-- **Conservation projection.** Fix a linear complement to the stoichiometric directions $P$
and project onto it parallel to $P$. Then $\Pi v=0$ exactly when $v\in P$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 5)][feliu2013simplifying] (not read; unverified).
Derived here. -/
noncomputable def conservationProjection [Fintype S] (P : Submodule ℝ (S → ℝ)) :
    (S → ℝ) →L[ℝ] (S → ℝ) :=
  (P.exists_isCompl.choose.projection P P.exists_isCompl.choose_spec.symm).toContinuousLinearMap

private theorem projection_cancel [Fintype S] {P : Submodule ℝ (S → ℝ)} {v d : S → ℝ}
    (hv : v ∈ P) : v + conservationProjection P d = 0 ↔ v = 0 ∧ d ∈ P := by
  have hcompl := P.exists_isCompl.choose_spec.symm
  have hproj : conservationProjection P d = 0 ↔ d ∈ P :=
    Submodule.projection_apply_eq_zero_iff hcompl
  constructor
  · intro h
    have hneg := eq_neg_of_add_eq_zero_left h
    have hmem : v ∈ P.exists_isCompl.choose := hneg ▸
      P.exists_isCompl.choose.neg_mem (Submodule.projection_apply_mem hcompl d)
    have hz : v = 0 := (Submodule.disjoint_def.mp hcompl.disjoint) v hmem hv
    exact ⟨hz, hproj.mp (by simpa [hz] using h)⟩
  · rintro ⟨rfl, hd⟩
    simp [hproj.mpr hd]

/-- **Augmented steady-state equations in core coordinates.** For monomials $m_y=c^y$,
write $F(c)$ for the reduced velocity and $P$ for the conserved directions' common kernel.
The square residual is $F(c)+\Pi(c+\sum_y a_y c^yY_y-t)$, with $\Pi$ the projection
along $P$; its derivative is taken at fixed rates and conserved amounts.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 4)][feliu2013simplifying] (not read; unverified).
Here the conserved equations use complementary coordinates. -/
noncomputable def residual [Fintype S] [Fintype C] (Y : C → S → ℕ) (r : C → C → Prop)
    (k : Matrix C C ℝ) (t : S → ℝ) (a : C → ℝ) (c : S → ℝ) : S → ℝ :=
  speciesFlux Y (drift k (monomial c ∘ Y)) +
    conservationProjection (directions Y r) (c + speciesFlux Y (a * (monomial c ∘ Y)) - t)

/-- **Zeros are precisely the canonical steady states at the prescribed amounts.** On the
positive orthant the square residual vanishes if and only if the core velocity vanishes and
all laws have their required values $T_w=w\cdot t$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 4–5)][feliu2013simplifying] (not read; unverified). -/
theorem canonical_mem_iff [Fintype S] [Fintype C] {Y : C → S → ℕ} {r : C → C → Prop}
    {k : Matrix C C ℝ} (hk : ∀ y z, k z y ≠ 0 → r y z) {t : S → ℝ} {a : C → ℝ} {c : S → ℝ} :
    c ∈ canonicalFiber Y r k a (fun w => w.val ⬝ᵥ t) ↔
      (∀ s, 0 < c s) ∧ residual Y r k t a c = 0 := by
  unfold canonicalFiber residual
  rw [projection_cancel (velocity_direction Y r k hk _)]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change (∀ w : laws Y r, _ = _) ↔ ∀ w : laws Y r, w.val ⬝ᵥ _ = 0
  apply forall_congr'
  intro w
  simp only [dotProduct_sub, dotProduct_add, dot_flux, Pi.mul_apply, sub_eq_zero, mul_assoc]

private theorem partial_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → E} (hf : ContDiff ℝ 1 f) (b : ℝ) (x : E) :
    fderiv ℝ (fun z => f (b, z)) x =
      fderiv ℝ f (b, x) ∘L ContinuousLinearMap.inr ℝ ℝ E :=
  ((hf.differentiable one_ne_zero (b, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right b x)).fderiv

private theorem continue_one [Fintype S] (f : ℝ × (S → ℝ) → S → ℝ) (hf : ContDiff ℝ 1 f)
    (x : S → ℝ) (hx : ∀ s, 0 < x s) (hz : f (0, x) = 0)
    (hr : (fderiv ℝ (fun c => f (0, c)) x).IsInvertible) :
    ∃ g : ℝ → S → ℝ, ContinuousAt g 0 ∧ g 0 = x ∧ ∀ᶠ b in 𝓝 0,
      (∀ s, 0 < g b s) ∧ f (b, g b) = 0 ∧ (fderiv ℝ (fun c => f (b, c)) (g b)).IsInvertible := by
  rw [partial_derivative hf] at hr
  have hc := hf.contDiffAt (x := (0, x))
  have heq := hc.implicitFunction_apply_self one_ne_zero hr
  change hc.implicitFunction one_ne_zero hr 0 = x at heq
  have hcont := (hc.contDiffAt_implicitFunction one_ne_zero hr).continuousAt
  refine ⟨hc.implicitFunction one_ne_zero hr, hcont, heq, ?_⟩
  have hpos : ∀ᶠ b in 𝓝 0, ∀ s, 0 < hc.implicitFunction one_ne_zero hr b s := by
    apply Filter.eventually_all.mpr
    intro s
    apply ((continuous_apply s).continuousAt.comp hcont).eventually (lt_mem_nhds ?_)
    change 0 < hc.implicitFunction one_ne_zero hr 0 s
    rw [heq]
    exact hx s
  have hpair : ContinuousAt (fun b => (b, hc.implicitFunction one_ne_zero hr b)) 0 :=
    continuousAt_id.prodMk hcont
  have hj : Continuous (fun p : ℝ × (S → ℝ) =>
      (fderiv ℝ f p) ∘L ContinuousLinearMap.inr ℝ ℝ (S → ℝ)) :=
    (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hrbase : (fderiv ℝ f (0, hc.implicitFunction one_ne_zero hr 0) ∘L
      ContinuousLinearMap.inr ℝ ℝ (S → ℝ)).IsInvertible := by rwa [heq]
  have hr0 := hrbase.eventually_nhds
  filter_upwards [hpos, hc.eventually_apply_implicitFunction one_ne_zero hr,
    (hj.continuousAt.comp hpair).eventually hr0] with b hb hzero hinv
  exact ⟨hb, hzero.trans hz, partial_derivative hf b _ ▸ hinv⟩

private theorem continue_family [Fintype S] {n : ℕ} (f : ℝ × (S → ℝ) → S → ℝ)
    (hf : ContDiff ℝ 1 f) (x : Fin n ↪ (S → ℝ)) (hx : ∀ i s, 0 < x i s)
    (hz : ∀ i, f (0, x i) = 0) (hr : ∀ i, (fderiv ℝ (fun c => f (0, c)) (x i)).IsInvertible) :
    ∀ᶠ b in 𝓝 0, ∃ z : Fin n ↪ (S → ℝ), ∀ i, (∀ s, 0 < z i s) ∧ f (b, z i) = 0 ∧
      (fderiv ℝ (fun c => f (b, c)) (z i)).IsInvertible := by
  choose g hc hg hroot using fun i => continue_one f hf (x i) (hx i) (hz i) (hr i)
  have hsep : ∀ᶠ b in 𝓝 0, ∀ i j, i ≠ j → g i b ≠ g j b := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ hne => (hne h).elim
    · have hdist : g i 0 ≠ g j 0 := by simpa only [hg] using x.injective.ne h
      exact ((hc i).prodMk (hc j)).eventually
        (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hdist) |>.mono fun _ hb _ => hb
  filter_upwards [hsep, Filter.eventually_all.mpr hroot] with b hb hrb
  exact ⟨⟨fun i => g i b, fun i j h => by_contra fun hn => hb i j hn h⟩, hrb⟩

private theorem smooth_family [Fintype S] [Fintype C] (Y : C → S → ℕ) (r : C → C → Prop)
    (k : Matrix C C ℝ) (t : S → ℝ) (a d : C → ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × (S → ℝ) => residual Y r k t (a + p.1 • d) p.2) := by
  unfold residual
  apply ContDiff.add
  · apply contDiff_pi.mpr
    intro s
    dsimp [speciesFlux, drift, Matrix.mulVec, dotProduct, Function.comp_apply, monomial_eq_prod]
    fun_prop
  · apply (conservationProjection (directions Y r)).contDiff.comp
    apply contDiff_pi.mpr
    intro s
    dsimp [speciesFlux, Function.comp_apply, monomial_eq_prod]
    fun_prop

/-- **Persistence of distinct regular positive roots.** Fix the effective rates and the
conserved amounts. If the square steady-state equations have $N$ distinct positive roots
with invertible Jacobian at $a$, then at $a+\epsilon d$ they have at least $N$ such roots,
for all sufficiently small $|\epsilon|$. This uses one common perturbation for all roots.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 5)][feliu2013simplifying] (not read; unverified).
The implicit function theorem is applied to all roots at once. -/
theorem persist [Fintype S] [Fintype C] {n : ℕ} (Y : C → S → ℕ) (r : C → C → Prop)
    (k : Matrix C C ℝ) (t : S → ℝ) (a d : C → ℝ) (x : Fin n ↪ (S → ℝ))
    (hx : ∀ i s, 0 < x i s) (hz : ∀ i, residual Y r k t a (x i) = 0)
    (hr : ∀ i, (fderiv ℝ (residual Y r k t a) (x i)).IsInvertible) :
    ∀ᶠ b : ℝ in 𝓝 0, ∃ z : Fin n ↪ (S → ℝ), ∀ i, (∀ s, 0 < z i s) ∧
      residual Y r k t (a + b • d) (z i) = 0 ∧
      (fderiv ℝ (residual Y r k t (a + b • d)) (z i)).IsInvertible := by
  apply continue_family _ (smooth_family Y r k t a d) x hx
  · simpa using hz
  · simpa using hr

/-- **Regular positive fiber in core coordinates.** Let $R_{a,k,t}(c)$ denote the square
augmented residual. At fixed rates and conserved amounts the regular fiber is
$$
\{c : (\forall s,\ c_s>0),\ R_{a,k,t}(c)=0,\ \det D_cR_{a,k,t}(c)\ne0\}.
$$
The determinant condition means that the derivative with respect to the concentrations is
invertible.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 4)][feliu2013simplifying] (not read; unverified).
Here nonsingularity refers to the augmented equations. -/
def regularFiber [Fintype S] [Fintype C] (Y : C → S → ℕ) (r : C → C → Prop) (k : Matrix C C ℝ)
    (t : S → ℝ) (a : C → ℝ) : Set (S → ℝ) :=
  {c | (∀ s, 0 < c s) ∧ residual Y r k t a c = 0 ∧
    (fderiv ℝ (residual Y r k t a) c).IsInvertible}

/-- **Strict-subclass upper bound for nondegenerate states only.** Suppose every canonical
model with strictly positive dead-end rates on $Q$ has at most $N$ positive steady states.
If $a_y\ge0$ has support contained in $Q$, the regular fiber at $a$ has at most $N$ points.
The perturbation uses $a_y+\epsilon$ on $Q$ with $\epsilon>0$; zero is never used as the
forward rate of an edge present in the larger class.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Corollary 1)][feliu2013simplifying] (not read; unverified).
In a strict subclass, the bound here applies to nondegenerate states only. -/
theorem upper_subclass [Fintype S] [Fintype C] (Y : C → S → ℕ) (r : C → C → Prop)
    (k : Matrix C C ℝ) (hk : ∀ y z, k z y ≠ 0 → r y z) (t : S → ℝ) (a : C → ℝ)
    (ha : ∀ y, 0 ≤ a y) (Q : Set C) (hsub : ∀ y, 0 < a y → y ∈ Q) (n : ℕ)
    (hbound : ∀ b : C → ℝ, (∀ y, 0 ≤ b y) → (∀ y, 0 < b y ↔ y ∈ Q) →
      AtMost n (canonicalFiber Y r k b (fun w => w.val ⬝ᵥ t))) :
    AtMost n (regularFiber Y r k t a) := by
  classical
  rintro ⟨f⟩
  have hp := persist Y r k t a (Q.indicator fun _ => 1) (f.trans (Function.Embedding.subtype _))
    (fun i => (f i).property.1) (fun i => (f i).property.2.1) (fun i => (f i).property.2.2)
  have hp' := (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually hp
  obtain ⟨r', hr', z, hz⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and hp').exists
  have hb : 0 < r'⁻¹ := inv_pos.mpr hr'
  generalize r'⁻¹ = b at hb hz
  have hb0 (y : C) : 0 ≤ (a + b • Q.indicator (fun _ => (1 : ℝ)) : C → ℝ) y := by
    by_cases hy : y ∈ Q <;> simp [hy, ha, add_nonneg, hb.le]
  have hsupport (y : C) : 0 < (a + b • Q.indicator (fun _ => (1 : ℝ)) : C → ℝ) y ↔ y ∈ Q := by
    by_cases hy : y ∈ Q
    · simp [hy, add_pos_of_nonneg_of_pos (ha y) hb]
    · simpa [hy] using le_of_not_gt (fun h => hy (hsub y h))
  refine hbound _ hb0 hsupport ⟨⟨fun i => ⟨z i, ?_⟩, ?_⟩⟩
  · exact (canonical_mem_iff (Y := Y) (t := t) hk).mpr ⟨(hz i).1, (hz i).2.1⟩
  · intro i j hij
    exact z.injective (congrArg Subtype.val hij)

private theorem regular_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E →L[ℝ] E} : L.IsInvertible ↔ ∀ v, L v = 0 → v = 0 := by
  constructor
  · intro h v hv
    exact h.injective (hv.trans (map_zero L).symm)
  · intro h
    have hinj : Function.Injective L.toLinearMap :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩

private theorem implicit_block_regular {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : E × V → E} {u : E → V} (L : V →L[ℝ] V) (hl : Function.Injective L) {x : E}
    (hg : DifferentiableAt ℝ g (x, u x)) (hu : DifferentiableAt ℝ u x) :
    (fderiv ℝ (fun p : E × V => (g p, L (p.2 - u p.1))) (x, u x)).IsInvertible ↔
      (fderiv ℝ (fun c => g (c, u c)) x).IsInvertible := by
  have hfull := hg.hasFDerivAt.prodMk
    (L.hasFDerivAt.comp (x, u x) (hasFDerivAt_snd.sub (hu.hasFDerivAt.comp _ hasFDerivAt_fst)))
  have hred := hg.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)
  simp only [Function.comp_def, Pi.sub_apply, id_eq] at hfull hred
  rw [hfull.fderiv, hred.fderiv, regular_kernel, regular_kernel]
  constructor
  · intro h v hv
    have heq := h (v, fderiv ℝ u x v) (Prod.ext hv (by simp))
    exact congrArg Prod.fst heq
  · rintro h ⟨v, w⟩ hw
    have hbottom : L (w - fderiv ℝ u x v) = 0 := congrArg Prod.snd hw
    have heq := sub_eq_zero.mp (hl (hbottom.trans (map_zero L).symm))
    subst w
    have htop := h v (congrArg Prod.fst hw)
    subst v
    simp

/-- **Full augmented extension residual.** In the original concentration coordinates $(c,u)$,
use the core-species velocity plus $\Pi(c+\sum_iY_{z(i)}u_i-t)$ and the unmodified
intermediate balances $Bm(c)-Mu$. This is a square system in all species, not a Jacobian
computed with the intermediates held fixed.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 4)][feliu2013simplifying] (not read; unverified).
Here the conserved equations use complementary coordinates. -/
noncomputable def extensionResidual [Fintype S] [Fintype C] [Fintype I] [DecidableEq I]
    (Y : C → S → ℕ) (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ)
    (he : Exits D H) (t : S → ℝ) (p : (S → ℝ) × (I → ℝ)) : (S → ℝ) × (I → ℝ) :=
  (extensionCoreField Y K B D p.1 p.2 + conservationProjection (directions Y (collapsed K B D H))
    (p.1 + speciesFlux (Y ∘ outlet he) p.2 - t), B *ᵥ (monomial p.1 ∘ Y) - loss D H *ᵥ p.2)

private theorem projection_eq_of_totals [Fintype S] (Y : C → S → ℕ) (r : C → C → Prop)
    {a b : S → ℝ} (h : ∀ w : laws Y r, w.val ⬝ᵥ a = w.val ⬝ᵥ b) :
    conservationProjection (directions Y r) a = conservationProjection (directions Y r) b := by
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.projection_apply_eq_zero_iff
    (directions Y r).exists_isCompl.choose_spec.symm).mpr
  intro w
  rw [dotProduct_sub, h w, sub_self]

/-- **Jacobian equivalence after elimination.** At $u=\mu m(c)$ the full extension Jacobian
in augmented species coordinates is invertible exactly when the reduced conserved Jacobian
is invertible. The lower-right block is $-M$, so this is genuine elimination of tangent
variables, not an inference of nondegeneracy merely from a bijection of zero sets.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 4)][feliu2013simplifying] (not read; unverified). -/
theorem extension_regular_iff [Fintype S] [Fintype C] [Fintype I] [DecidableEq I]
    {Y : C → S → ℕ} {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) {t : S → ℝ} {c : S → ℝ} :
    (fderiv ℝ (extensionResidual Y K B D H he t) (c, mu B D H *ᵥ (monomial c ∘ Y))).IsInvertible ↔
      (fderiv ℝ (residual Y (collapsed K B D H) (effective K B D H) t
        (binding (ClassComplex Y (collapsed K B D H) B) (mu B D H))) c).IsInvertible := by
  have hbala (c' : S → ℝ) :=
    (intermediate_steady_iff (B := B) (m := (monomial c' ∘ Y)) hd hh he).mpr rfl
  have heqn (p : (S → ℝ) × (I → ℝ)) : B *ᵥ (monomial p.1 ∘ Y) - loss D H *ᵥ p.2 =
      (-loss D H) *ᵥ (p.2 - mu B D H *ᵥ (monomial p.1 ∘ Y)) := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_sub, ← sub_eq_zero.mp (hbala p.1)]
    abel
  have hred (x : S → ℝ) : (extensionResidual Y K B D H he t (x, mu B D H *ᵥ (monomial x ∘ Y))).1 =
      residual Y (collapsed K B D H) (effective K B D H) t
        (binding (ClassComplex Y (collapsed K B D H) B) (mu B D H)) x := by
    unfold extensionResidual residual
    dsimp only [Prod.fst, Prod.snd]
    rw [reduced_field Y K B hd hh he]
    apply congrArg (_ + ·)
    apply projection_eq_of_totals
    intro w
    simp only [dotProduct_sub, dotProduct_add, dot_flux]
    change _ + (∑ i, value Y w (outlet he i) * _) - _ = _
    rw [totals_collapse Y K hb hd hh he]
    simp only [Pi.mul_apply, mul_assoc]
  have hg : DifferentiableAt ℝ (fun p => (extensionResidual Y K B D H he t p).1)
      (c, mu B D H *ᵥ (monomial c ∘ Y)) := by
    unfold extensionResidual extensionCoreField speciesFlux drift Matrix.mulVec dotProduct
    simp only [Function.comp_apply, monomial_eq_prod]
    fun_prop
  have hu : DifferentiableAt ℝ (fun x => mu B D H *ᵥ (monomial x ∘ Y)) c := by
    unfold Matrix.mulVec dotProduct
    simp only [Function.comp_apply, monomial_eq_prod]
    fun_prop
  have hblock := implicit_block_regular (-loss D H).mulVecLin.toContinuousLinearMap
    (Matrix.mulVec_injective_iff_isUnit.mpr (loss_inverse hd hh he).1.neg) hg hu
  have hfull : extensionResidual Y K B D H he t =
      fun p => ((extensionResidual Y K B D H he t p).1,
        (-loss D H) *ᵥ (p.2 - mu B D H *ᵥ (monomial p.1 ∘ Y))) :=
    funext fun p => Prod.ext rfl (heqn p)
  rw [hfull, ← funext hred]
  exact hblock

/-- **Nondegenerate extension fiber.** Positive steady states at the conserved amounts
$w\cdot t$ are retained precisely when the full augmented species Jacobian is invertible.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 4)][feliu2013simplifying] (not read; unverified). -/
def regularExtension [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] (Y : C → S → ℕ)
    (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ)
    (he : Exits D H) (t : S → ℝ) : Set ((S → ℝ) × (I → ℝ)) :=
  {p | p ∈ extensionFiber Y K B D H he (fun w => w.val ⬝ᵥ t) ∧
    (fderiv ℝ (extensionResidual Y K B D H he t) p).IsInvertible}

private theorem effective_support {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ}
    {H : Matrix I I ℝ} [Fintype C] [Fintype I] [DecidableEq I] (hk : ∀ z y, 0 ≤ K z y)
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j) (he : Exits D H)
    (y z : C) (h : effective K B D H z y ≠ 0) : collapsed K B D H y z := by
  apply (effective_pos_iff (y := y) (z := z) hk hb hd hh he).mp
  exact (add_nonneg (hk z y) (sum_nonneg fun i _ =>
    mul_nonneg (hd z i) (mu_nonneg hb hd hh he i y))).lt_of_ne h.symm

private noncomputable def regularEquiv [Fintype S] [Fintype C] [Fintype I] [DecidableEq I]
    (Y : C → S → ℕ) {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hk : ∀ z y, 0 ≤ K z y) (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i)
    (hh : ∀ i j, 0 ≤ H i j) (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H) (t : S → ℝ) :
    regularExtension Y K B D H he t ≃ regularFiber Y (collapsed K B D H) (effective K B D H) t
      (binding (ClassComplex Y (collapsed K B D H) B) (mu B D H)) where
  toFun p := ⟨p.val.1, by
    have hmem := ((canonicalEquiv Y K hb hd hh hin he (fun w => w.val ⬝ᵥ t))
      ⟨p.val, p.property.1⟩).property
    obtain ⟨hpos, hzero⟩ :=
      (canonical_mem_iff (Y := Y) (t := t) (effective_support hk hb hd hh he)).mp hmem
    have hu := ((steady_iff (Y := Y) (K := K) (B := B) hd hh he).mp p.property.1.2.2.1).2
    have hr := p.property.2
    obtain ⟨⟨c, u⟩, hp⟩ := p
    change u = mu B D H *ᵥ (monomial c ∘ Y) at hu
    subst u
    exact ⟨hpos, hzero, (extension_regular_iff (Y := Y) (K := K) hb hd hh he).mp hr⟩⟩
  invFun c := ⟨(c.val, mu B D H *ᵥ (monomial c.val ∘ Y)), by
    obtain ⟨hpos, hzero, hr⟩ := c.property
    have hmem := (canonical_mem_iff (Y := Y) (t := t) (effective_support hk hb hd hh he)).mpr
      ⟨hpos, hzero⟩
    exact ⟨((canonicalEquiv Y K hb hd hh hin he (fun w => w.val ⬝ᵥ t)).symm
      ⟨c.val, hmem⟩).property, (extension_regular_iff (Y := Y) (K := K) hb hd hh he).mpr hr⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl
    ((steady_iff (Y := Y) (K := K) (B := B) hd hh he).mp p.property.1.2.2.1).2.symm)
  right_inv _ := rfl

/-- **Nondegenerate upper bound for actual smaller extensions.** If the canonical model
on $Q$ has at most $N$ positive steady states for all positive dead-end ratios, an extension
whose class complexes lie in $Q$ has at most $N$ nondegenerate positive steady states per
compatibility class. This includes the core model with no intermediates.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Corollary 1)][feliu2013simplifying] (not read; unverified).
The strict-subclass conclusion here is restricted to regular points. -/
theorem upper_smaller_extension [Fintype S] [Fintype C] [Fintype I] [DecidableEq I]
    (Y : C → S → ℕ) {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hk : ∀ z y, 0 ≤ K z y) (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i)
    (hh : ∀ i j, 0 ≤ H i j) (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H)
    (Q : Set C) (hsub : ∀ y, ClassComplex Y (collapsed K B D H) B y → y ∈ Q) (t : S → ℝ) (n : ℕ)
    (hbound : ∀ a : C → ℝ, (∀ y, 0 ≤ a y) → (∀ y, 0 < a y ↔ y ∈ Q) →
      AtMost n (canonicalFiber Y (collapsed K B D H) (effective K B D H) a (fun w => w.val ⬝ᵥ t))) :
    AtMost n (regularExtension Y K B D H he t) := by
  classical
  rintro ⟨f⟩
  refine upper_subclass Y _ _ (effective_support hk hb hd hh he) t _ (fun y => ?_) Q
    (fun y hy => hsub y ((binding_pos_iff (Y := Y) (y := y) hb hd hh he).mp hy)) n hbound
    ⟨f.trans (regularEquiv Y hk hb hd hh hin he t).toEmbedding⟩
  unfold binding
  split_ifs <;> first | exact le_rfl | exact sum_nonneg fun i _ => mu_nonneg hb hd hh he i y

private theorem route_scaled {H : Matrix I I ℝ} {l : ℝ} (hl : 0 < l) {i j : I} :
    Route (l • H) i j ↔ Route H i j := by
  have hedge : (fun a b => 0 < (l • H) b a) = (fun a b => 0 < H b a) := by
    funext a b
    exact propext (by simp [hl])
  simp only [Route, hedge]

private theorem binding_scaled [Fintype I] (P : C → Prop) (M : Matrix I C ℝ) (l : ℝ) :
    binding P (l • M) = l • binding P M := by
  classical
  funext y
  by_cases hy : P y <;> simp [binding, hy, Finset.mul_sum]

/-- **Lifting nondegenerate positive steady states of a realizable core.** Choose rates
realizing the desired effective core rates $\tau$. Given $N$ distinct nondegenerate positive
core states in one class, for every sufficiently large $\lambda$ the extension with outgoing
intermediate rates $\lambda D,\lambda H$ has at least $N$ nondegenerate positive states at
the same conserved amounts. The effective rates remain $\tau$, while $\mu$ is divided by
$\lambda$; no realization assumption on any other core rate vector is needed.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 4)][feliu2013simplifying] (not read; unverified). -/
theorem lift_core [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] (Y : C → S → ℕ)
    {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hk : ∀ z y, 0 ≤ K z y) (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i)
    (hh : ∀ i j, 0 ≤ H i j) (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H) (t : S → ℝ)
    {n : ℕ} (f : Fin n ↪ regularFiber Y (collapsed K B D H) (effective K B D H) t 0) :
    ∀ᶠ l : ℝ in Filter.atTop, ∃ he' : Exits (l • D) (l • H),
      Nonempty (Fin n ↪ regularExtension Y K B (l • D) (l • H) he' t) := by
  have hnear := persist Y (collapsed K B D H) (effective K B D H) t 0
    (binding (ClassComplex Y (collapsed K B D H) B) (mu B D H))
    (f.trans (Function.Embedding.subtype _)) (fun i => (f i).property.1)
    (fun i => (f i).property.2.1) (fun i => (f i).property.2.2)
  filter_upwards [(tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually hnear,
    Filter.eventually_gt_atTop (0 : ℝ)] with l hfamily hl
  obtain ⟨z, hz⟩ := hfamily
  have hd' (y : C) (i : I) : 0 ≤ (l • D) y i := mul_nonneg hl.le (hd y i)
  have hh' (i j : I) : 0 ≤ (l • H) i j := mul_nonneg hl.le (hh i j)
  have he' : Exits (l • D) (l • H) := by
    intro i
    obtain ⟨j, hp, y, hpos⟩ := he i
    exact ⟨j, (route_scaled hl).mpr hp, y, mul_pos hl hpos⟩
  have hin' (i : I) : ∃ y, Feeds B (l • H) y i := by
    obtain ⟨y, j, hy, hp⟩ := hin i
    exact ⟨y, j, hy, (route_scaled hl).mpr hp⟩
  have hscale := (rescale K B hd hh he hl).2
  have hgraph : collapsed K B (l • D) (l • H) = collapsed K B D H := by
    funext y v
    exact propext ((effective_pos_iff (y := y) (z := v) hk hb hd' hh' he').symm.trans
      (hscale.2.symm ▸ effective_pos_iff (y := y) (z := v) hk hb hd hh he))
  refine ⟨he', ⟨Function.Embedding.trans ?_
    (regularEquiv Y hk hb hd' hh' hin' he' t).symm.toEmbedding⟩⟩
  rw [hgraph, hscale.2, hscale.1, binding_scaled]
  exact ⟨fun i => ⟨z i, by simpa only [regularFiber, Set.mem_ofPred_eq, zero_add] using hz i⟩,
    fun _ _ h => z.injective (congrArg Subtype.val h)⟩

/-- **Extension by zero from the active complexes.** For $u$ indexed by $Q$, set
$\bar u_y=u_y$ on $Q$ and $\bar u_y=0$ elsewhere; no species is introduced outside $Q$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 4)][feliu2013simplifying] (not read; unverified).
Derived here. -/
noncomputable def extendActive (Q : Set C) (u : Q → ℝ) (y : C) : ℝ := by
  classical
  exact if hy : y ∈ Q then u ⟨y, hy⟩ else 0

/-- **Canonical model with explicit dead-end reactions.** For each $y\in Q$ attach one
$y\rightleftharpoons U_y$ with rates $q_y a_y$ and $q_y$. With $m_y=c^y$ the binding flux is
$J_y=q_y(a_y m_y-u_y)$. The two velocity blocks are $F(c)-\sum_yY_y\bar J_y$ and $J$;
only the added species are summed in the correction to each conservation law.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 4)][feliu2013simplifying] (not read; unverified). -/
def deadEndFiber [Fintype S] [Fintype C] (Y : C → S → ℕ) (r : C → C → Prop) (k : Matrix C C ℝ)
    (Q : Set C) (a : C → ℝ) (q : Q → ℝ) (T : laws Y r → ℝ) : Set ((S → ℝ) × (Q → ℝ)) :=
  {p | (∀ s, 0 < p.1 s) ∧ (∀ j, 0 < p.2 j) ∧
    speciesFlux Y (drift k (monomial p.1 ∘ Y)) -
      speciesFlux Y (extendActive Q fun j => q j * (a j * (monomial p.1 ∘ Y) j - p.2 j)) = 0 ∧
    (∀ j, q j * (a j * (monomial p.1 ∘ Y) j - p.2 j) = 0) ∧
    ∀ w : laws Y r, w.val ⬝ᵥ p.1 + ∑ y, value Y w y * extendActive Q p.2 y = T w}

/-- **Dead-end reconstruction with strictly positive rates.** If $q_y>0$ and the positive
support of $a\ge0$ is exactly $Q$, projection from the explicit canonical network is a
bijection to the canonical core-coordinate fiber. Its inverse appends $u_y=a_y c^y$ on $Q$.
Every strictly positive pair of forward and reverse rates is represented by its ratio and
reverse rate here.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 4)][feliu2013simplifying] (not read; unverified). -/
noncomputable def deadEndEquiv [Fintype S] [Fintype C] (Y : C → S → ℕ) (r : C → C → Prop)
    (k : Matrix C C ℝ) (Q : Set C) (a : C → ℝ) (ha : ∀ y, 0 ≤ a y) (hQ : ∀ y, 0 < a y ↔ y ∈ Q)
    (q : Q → ℝ) (hq : ∀ j, 0 < q j) (T : laws Y r → ℝ) :
    deadEndFiber Y r k Q a q T ≃ canonicalFiber Y r k a T := by
  classical
  have hext (m : C → ℝ) (y : C) : extendActive Q (fun j => a j * m j) y = a y * m y := by
    by_cases hy : y ∈ Q
    · simp [extendActive, hy]
    · have hz := le_antisymm (le_of_not_gt fun h => hy ((hQ y).mp h)) (ha y)
      simp [extendActive, hy, hz]
  have hflux : speciesFlux Y (extendActive Q fun _ => 0) = 0 := by
    ext s
    simp [speciesFlux, extendActive]
  refine ⟨fun p => ⟨p.val.1, ?_⟩, fun c => ⟨(c.val, fun j => a j * (monomial c.val ∘ Y) j), ?_⟩,
    ?_, fun _ => rfl⟩
  · obtain ⟨hc, _, hs, hj, ht⟩ := p.property
    have hu (j : Q) := sub_eq_zero.mp ((mul_eq_zero.mp (hj j)).resolve_left (hq j).ne')
    have hfun := funext hu
    have hjfun := funext hj
    rw [hjfun, hflux, sub_zero] at hs
    refine ⟨hc, hs, fun w => ?_⟩
    simpa only [← hfun, hext, mul_assoc] using ht w
  · obtain ⟨hc, hs, ht⟩ := c.property
    refine ⟨hc, fun j => mul_pos ((hQ j).mpr j.property) (prod_pos fun s _ => pow_pos (hc s) _),
      ?_, ?_, fun w => ?_⟩
    · simpa only [sub_self, mul_zero, hflux, sub_zero] using hs
    · simp
    · simpa only [hext, mul_assoc] using ht w
  · intro p
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact sub_eq_zero.mp ((mul_eq_zero.mp (p.property.2.2.2.1 j)).resolve_left (hq j).ne')

attribute [inherit_doc binding] binding.eq_1
attribute [inherit_doc regularFiber] regularFiber.eq_1
attribute [inherit_doc extendActive] extendActive.eq_1

end Domains.Biology.SystemsBiology.IntermediatePersistence
