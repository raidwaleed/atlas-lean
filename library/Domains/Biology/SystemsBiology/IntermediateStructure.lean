/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.IntermediateKinetics
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# **Conservation laws and linkage classes under intermediate elimination**

For an edge relation $r$ and composition vectors $Y_x$, a species weight $w$ is a law
if $w\cdot Y_x=w\cdot Y_z$ along every edge $x\to z$. The weight of an intermediate is
fixed by any core complex reachable from it. Distinct inputs to one intermediate give
the same weight; no unique input or output complex is assumed.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–3)][feliu2013simplifying] (not read; unverified).
Both input and exit paths are required here.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.IntermediateStructure

open Finset Matrix Relation IntermediateKinetics
open MathlibExt.Biology.Dynamics.ComplexBalanced

variable {C I S V X : Type*}

/-- **Extension graph.** On core complexes and intermediates $C\sqcup I$ the four blocks
of the directed edge relation select precisely the strictly positive rates $K,B,D,H$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
def extended (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ) :
    C ⊕ I → C ⊕ I → Prop
  | .inl y, .inl z => 0 < K z y
  | .inl y, .inr i => 0 < B i y
  | .inr i, .inl z => 0 < D z i
  | .inr i, .inr j => 0 < H j i

/-- **Collapsed graph.** There is a core edge $y\to z$ if $K_{zy}>0$ or if $y$ feeds
an intermediate $i$ with $D_{zi}>0$. A return to the same complex has zero displacement.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
def collapsed (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ)
    (y z : C) : Prop := 0 < K z y ∨ ∃ i, Feeds B H y i ∧ 0 < D z i

/-- **Exit representative.** For each $i$, choose an output core complex $z(i)$ reached
via an internal route followed by a positive exit. Component values do not depend on this choice.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 1)][feliu2013simplifying] (not read; unverified). -/
noncomputable def outlet {D : Matrix C I ℝ} {H : Matrix I I ℝ} (he : Exits D H) (i : I) : C :=
  (he i).choose_spec.2.choose

private theorem feeds_tail {B : Matrix I C ℝ} {H : Matrix I I ℝ} {y : C} {a b : I}
    (hf : Feeds B H y a) (hp : Route H a b) : Feeds B H y b := by
  obtain ⟨j, hj, hja⟩ := hf
  exact ⟨j, hj, hja.trans hp⟩

private theorem to_outlet {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ}
    {H : Matrix I I ℝ} (he : Exits D H) {y : C} {i : I} (hf : Feeds B H y i) :
    collapsed K B D H y (outlet he i) :=
  Or.inr ⟨(he i).choose, feeds_tail hf (he i).choose_spec.1, (he i).choose_spec.2.choose_spec⟩

private theorem extend_constant {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ}
    {H : Matrix I I ℝ} (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H)
    (f : C → X) (hf : ∀ a b, collapsed K B D H a b → f a = f b) :
    ∀ a b, extended K B D H a b →
      Sum.elim f (f ∘ outlet he) a = Sum.elim f (f ∘ outlet he) b := by
  rintro (a | i) (b | j) hab
  · exact hf a b (Or.inl hab)
  · exact hf a _ (to_outlet he ⟨j, hab, .refl⟩)
  · obtain ⟨y, hy⟩ := hin i
    exact (hf _ _ (to_outlet he hy)).symm.trans (hf y b (Or.inr ⟨i, hy, hab⟩))
  · obtain ⟨y, hy⟩ := hin i
    exact (hf _ _ (to_outlet he hy)).symm.trans
      (hf y _ (to_outlet he (feeds_tail hy (.single hab))))

private theorem route_constant {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ}
    {H : Matrix I I ℝ} {f : C ⊕ I → X} (hf : ∀ a b, extended K B D H a b → f a = f b)
    {i j : I} (hp : Route H i j) : f (.inr i) = f (.inr j) := by
  induction hp with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hf _ _ hab)

private theorem restrict_constant {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ}
    {H : Matrix I I ℝ} {f : C ⊕ I → X} (hf : ∀ a b, extended K B D H a b → f a = f b)
    {y z : C} (h : collapsed K B D H y z) : f (.inl y) = f (.inl z) := by
  rcases h with hyz | ⟨i, ⟨j, hy, hp⟩, hz⟩
  · exact hf _ _ hyz
  · exact (hf (.inl y) (.inr j) hy).trans ((route_constant hf hp).trans (hf _ _ hz))

private theorem outlet_constant {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ}
    {H : Matrix I I ℝ} (he : Exits D H) {f : C ⊕ I → X}
    (hf : ∀ a b, extended K B D H a b → f a = f b) (i : I) : f (.inr i) = f (.inl (outlet he i)) :=
  (route_constant hf (he i).choose_spec.1).trans (hf _ _ (he i).choose_spec.2.choose_spec)

/-- **Bijection of linkage classes.** The components (vertices modulo the edge identifications)
of the extension graph and the collapsed graph are in bijection, by replacing intermediates
with their core outputs $i\mapsto z(i)$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 1)][feliu2013simplifying] (not read; unverified). -/
noncomputable def linkageEquiv (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ)
    (H : Matrix I I ℝ) (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H) :
    Quot (extended K B D H) ≃ Quot (collapsed K B D H) where
  toFun := Quot.lift (Sum.elim (Quot.mk _) (Quot.mk _ ∘ outlet he))
    (by exact extend_constant hin he (Quot.mk _) (fun _ _ => Quot.sound))
  invFun := Quot.lift (fun y => Quot.mk _ (.inl y))
    (by exact fun _ _ h => restrict_constant (f := Quot.mk _) (fun _ _ => Quot.sound) h)
  left_inv := by
    apply Quot.ind
    rintro (a | i)
    · rfl
    · exact (outlet_constant he (f := Quot.mk _) (K := K) (B := B) (fun _ _ => Quot.sound) i).symm
  right_inv := by
    apply Quot.ind
    intro _
    rfl

/-- **Extension compositions.** Core complexes have vector $(Y_y,0)$; intermediate $i$
has vector $(0,e_i)$, so it occurs only as its own singleton complex.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
def compositions [DecidableEq I] (Y : C → S → ℕ) : C ⊕ I → S ⊕ I → ℕ
  | .inl y => Sum.elim (Y y) 0
  | .inr i => Sum.elim 0 (Pi.single i 1)

/-- **Complex value of a law.** A species weight $w$ assigns the value
$P(w,y)=\sum_s w_s Y_{ys}$ to complex $y$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 1)][feliu2013simplifying] (not read; unverified). -/
noncomputable def value [Fintype S] (Y : V → S → ℕ) (w : S → ℝ) (y : V) : ℝ :=
  ∑ s, w s * (Y y s : ℝ)

/-- **Linear conservation laws.** The space of all species weights $w$ satisfying
$P(w,a)=P(w,b)$ on every directed reaction $a\to b$ is a real vector subspace.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 1)][feliu2013simplifying] (not read; unverified). -/
noncomputable def laws [Fintype S] (Y : V → S → ℕ) (r : V → V → Prop) :
    Submodule ℝ (S → ℝ) where
  carrier := {w | ∀ a b, r a b → value Y w a = value Y w b}
  zero_mem' := by simp [value]
  add_mem' := by
    intro w t hw ht a b hab
    specialize hw a b hab
    specialize ht a b hab
    simpa [value, add_mul, sum_add_distrib] using congrArg₂ (· + ·) hw ht
  smul_mem' := by
    intro k w hw a b hab
    specialize hw a b hab
    simpa [value, Finset.mul_sum, mul_assoc] using congrArg (k * ·) hw

private theorem value_ext [Fintype S] [Fintype I] [DecidableEq I] (Y : C → S → ℕ)
    (w : S ⊕ I → ℝ) (z : C ⊕ I) : value (compositions Y) w z =
      Sum.elim (value Y (w ∘ Sum.inl)) (w ∘ Sum.inr) z := by
  cases z with
  | inl y => simp [value, compositions, Fintype.sum_sum_type, Function.comp_def]
  | inr i => simp [value, compositions, Fintype.sum_sum_type, Pi.single_apply, apply_ite]

/-- **Extension of species weights.** Keep $w_s$ on every core species and give an intermediate
$i$ the common component value $P(w,z(i))$ of an output complex.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 1)][feliu2013simplifying] (not read; unverified). -/
noncomputable def extendWeight [Fintype S] (Y : C → S → ℕ) {D : Matrix C I ℝ}
    {H : Matrix I I ℝ} (he : Exits D H) (w : S → ℝ) : S ⊕ I → ℝ :=
  Sum.elim w (value Y w ∘ outlet he)

private theorem extend_mem [Fintype S] [Fintype I] [DecidableEq I]
    {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    {Y : C → S → ℕ} (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H) {w : S → ℝ}
    (hw : w ∈ laws Y (collapsed K B D H)) :
    extendWeight Y he w ∈ laws (compositions Y) (extended K B D H) := by
  intro a b hab
  rw [value_ext, value_ext]
  exact extend_constant hin he _ hw a b hab

private theorem restrict_mem [Fintype S] [Fintype I] [DecidableEq I]
    {K : Matrix C C ℝ} {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    {Y : C → S → ℕ} {w : S ⊕ I → ℝ} (hw : w ∈ laws (compositions Y) (extended K B D H)) :
    w ∘ Sum.inl ∈ laws Y (collapsed K B D H) := by
  intro y z hyz
  simpa only [value_ext, Sum.elim_inl] using restrict_constant hw hyz

/-- **Linear bijection of conservation laws.** Every core law extends uniquely by the formula
$w_i=P(w,z(i))$ on intermediate $i$. Its inverse is restriction to the core species.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 1)][feliu2013simplifying] (not read; unverified). -/
noncomputable def lawEquiv [Fintype S] [Fintype I] [DecidableEq I] (Y : C → S → ℕ)
    (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ)
    (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H) :
    laws Y (collapsed K B D H) ≃ₗ[ℝ] laws (compositions Y) (extended K B D H) where
  toFun w := ⟨extendWeight Y he w, by exact extend_mem hin he w.property⟩
  invFun w := ⟨w.val ∘ Sum.inl, by exact restrict_mem w.property⟩
  left_inv _ := rfl
  right_inv w := by
    apply Subtype.ext
    funext v
    cases v with
    | inl s => rfl
    | inr i =>
      have hout := outlet_constant he w.property i
      simpa only [value_ext, extendWeight, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
        using hout.symm
  map_add' w t := by
    apply Subtype.ext
    funext v
    cases v with
    | inl s => rfl
    | inr i => simp [extendWeight, value, add_mul, sum_add_distrib]
  map_smul' r w := by
    apply Subtype.ext
    funext v
    cases v with
    | inl s => rfl
    | inr i => simp [extendWeight, value, Finset.mul_sum, mul_assoc]

/-- **Reaction-vector network of a complex graph.** Each edge $(a,b)$ is the ordinary
reaction $Y_a\to Y_b$ with displacement $Y_b-Y_a$ in species space.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
def network (Y : V → S → ℕ) (r : V → V → Prop) : ReactionNetwork S {e : V × V // r e.1 e.2} where
  src e := Y e.val.1
  prod e := Y e.val.2

/-- **Deficiency for a specified complex set.** With complexes indexed by $V$ and edges $r$,
$\delta=|V|-\ell-\dim\operatorname{span}\{Y_b-Y_a:a\to b\}$, where $\ell$ counts the
undirected linkage classes. The indexing retains all specified complexes, even isolated ones.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
noncomputable def deficiency (Y : V → S → ℕ) (r : V → V → Prop) : ℤ :=
  (Nat.card V : ℤ) - Nat.card (Quot r) - Module.finrank ℝ (network Y r).stoichiometricSubspace

private noncomputable def displacements (Y : V → S → ℕ) (r : V → V → Prop) :
    Matrix S {e : V × V // r e.1 e.2} ℝ :=
  Matrix.of fun s e => (Y e.val.2 s : ℝ) - Y e.val.1 s

private theorem rank_laws [Finite V] [Fintype S] (Y : V → S → ℕ) (r : V → V → Prop) :
    Module.finrank ℝ (network Y r).stoichiometricSubspace + Module.finrank ℝ (laws Y r) =
      Fintype.card S := by
  classical
  have hV : Fintype V := Fintype.ofFinite V
  have hker : LinearMap.ker (displacements Y r).transpose.mulVecLin = laws Y r := by
    ext w
    change ((displacements Y r).transpose *ᵥ w = 0) ↔ ∀ a b, r a b → value Y w a = value Y w b
    have hentry (e : {p : V × V // r p.1 p.2}) :
        ((displacements Y r).transpose *ᵥ w) e = value Y w e.val.2 - value Y w e.val.1 := by
      simp only [displacements, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
        value, sub_mul, sum_sub_distrib]
      simp only [mul_comm]
    constructor
    · intro h a b hab
      have heq := congrFun h ⟨(a, b), hab⟩
      rw [hentry] at heq
      exact (sub_eq_zero.mp heq).symm
    · intro h
      funext e
      rw [hentry, h _ _ e.property, sub_self, Pi.zero_apply]
  have hrank : (displacements Y r).rank =
      Module.finrank ℝ (network Y r).stoichiometricSubspace := by
    rw [← finrank_span_range_col]
    rfl
  have hdim := LinearMap.finrank_range_add_finrank_ker (displacements Y r).transpose.mulVecLin
  rwa [finrank_range_mulVecLin, rank_transpose, hrank, hker,
    Module.finrank_fintype_fun_eq_card] at hdim

/-- **Equality of linkage counts and deficiency.** When every intermediate has both an
input and an output path, $\ell_{\rm ext}=\ell_{\rm core}$ and $\delta_{\rm ext}=\delta_{\rm core}$:
adding $|I|$ complexes increases the stoichiometric rank by exactly $|I|$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 1 and Section 3)][feliu2013simplifying] (not read; unverified). -/
theorem linkage_deficiency [Finite S] [Finite C] [Finite I] [DecidableEq I] (Y : C → S → ℕ)
    (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ)
    (hin : ∀ i, ∃ y, Feeds B H y i) (he : Exits D H) :
    Nat.card (Quot (extended K B D H)) = Nat.card (Quot (collapsed K B D H)) ∧
      deficiency (compositions Y) (extended K B D H) = deficiency Y (collapsed K B D H) := by
  have hS : Fintype S := Fintype.ofFinite S
  have hC : Fintype C := Fintype.ofFinite C
  have hI : Fintype I := Fintype.ofFinite I
  have hlink := Nat.card_congr (linkageEquiv K B D H hin he)
  have hdim := (lawEquiv Y K B D H hin he).finrank_eq
  have hcore := rank_laws Y (collapsed K B D H)
  have hext := rank_laws (compositions Y) (extended K B D H)
  rw [Fintype.card_sum, ← hdim] at hext
  refine ⟨hlink, ?_⟩
  simp only [deficiency, hlink, Nat.card_eq_fintype_card, Fintype.card_sum]
  omega

/-- **Support of the effective rates.** A reduced edge has $\tau_{zy}>0$ exactly when a
direct positive rate or a directed route through intermediate complexes connects $y$ to $z$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 3)][feliu2013simplifying] (not read; unverified). -/
theorem effective_pos_iff [Fintype C] [Fintype I] [DecidableEq I] {K : Matrix C C ℝ}
    {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ} (hk : ∀ z y, 0 ≤ K z y)
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) {y : C} {z : C} : 0 < effective K B D H z y ↔ collapsed K B D H y z := by
  have hs (i : I) : 0 ≤ D z i * mu B D H i y := mul_nonneg (hd z i) (mu_nonneg hb hd hh he i y)
  change 0 < K z y + ∑ i, D z i * mu B D H i y ↔ _
  unfold collapsed
  have hsum : 0 ≤ ∑ i, D z i * mu B D H i y := sum_nonneg fun i _ => hs i
  by_cases hdir : 0 < K z y
  · exact iff_of_true (add_pos_of_pos_of_nonneg hdir hsum) (Or.inl hdir)
  have hzero := le_antisymm (le_of_not_gt hdir) (hk z y)
  simp only [lt_self_iff_false, false_or, hzero, zero_add, sum_pos_iff_of_nonneg (fun i _ => hs i),
    mem_univ, true_and]
  apply exists_congr
  intro i
  rw [← mu_pos_iff hb hd hh he]
  constructor
  · intro hp
    exact ⟨pos_of_mul_pos_right hp (hd z i), pos_of_mul_pos_left hp (mu_nonneg hb hd hh he i y)⟩
  · rintro ⟨hm, he'⟩
    exact mul_pos he' hm

/-- **Reassigning an intermediate to any of its inputs.** If $y$ feeds $i$ and $w$ is a core
law, then $w\cdot Y_y=w\cdot Y_{z(i)}$ for the selected output $z(i)$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorems 1–2)][feliu2013simplifying] (not read; unverified). -/
theorem input_value [Fintype S] {Y : C → S → ℕ} {K : Matrix C C ℝ} {B : Matrix I C ℝ}
    {D : Matrix C I ℝ} {H : Matrix I I ℝ} (he : Exits D H) (w : laws Y (collapsed K B D H))
    {y : C} {i : I} (hf : Feeds B H y i) : value Y w y = value Y w (outlet he i) :=
  w.property _ _ (to_outlet he hf)

attribute [inherit_doc extended] extended.eq_1 extended.eq_2 extended.eq_3 extended.eq_4
attribute [inherit_doc extendWeight] extendWeight.eq_1
attribute [inherit_doc network] network.eq_1
attribute [inherit_doc deficiency] deficiency.eq_1
attribute [inherit_doc value] value.eq_1
attribute [inherit_doc compositions] compositions.eq_1 compositions.eq_2

end Domains.Biology.SystemsBiology.IntermediateStructure
