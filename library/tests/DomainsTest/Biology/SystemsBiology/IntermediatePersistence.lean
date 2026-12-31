/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.IntermediatePersistence
import Mathlib.Tactic.NormNum

/-!
# **Tests for intermediate elimination and the sharpness of the canonical upper bound**

Take $A+2B\to A+3B$ and $2B\to B$, and attach $A+2B\rightleftharpoons Y$.
The enzyme example checks the exact rate reduction and deficiency; the two unanchored
intermediate networks show why input and exit paths matter. For the sharpness example the two
core reaction vectors are $(0,1)$ and $(0,-1)$. With the new species,
these become $(0,1,0)$ and $(0,-1,0)$; the binding vector is $(-1,-2,1)$
with its negative for release. Consequently the core conservation law is $a=T$,
and the law after adjoining the dead end is $a+u=T$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified).
The calculations here are direct for the displayed reactions; no general elimination or
persistence theorem is assumed.
-/

@[expose] public section

namespace DomainsTest.Biology.SystemsBiology.IntermediatePersistence.Sharpness

/-- **Core positive steady states.** For rates $k,l$ and amount $T$, these are
exactly the positive pairs with $a=T$ and $kab^2-lb^2=0$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified).
The example is derived here. -/
def coreFiber (k l T : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 = T ∧ k * x.1 * x.2 ^ 2 - l * x.2 ^ 2 = 0}

/-- **Continuum of core steady states.** At $k=l=T=1$, every $(1,b)$ with $b>0$
is a positive steady state of the same stoichiometric class.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified).
The example is derived here. -/
theorem core_continuum (b : ℝ) (hb : 0 < b) : (1, b) ∈ coreFiber 1 1 1 := by
  exact ⟨zero_lt_one, hb, rfl, by simp⟩

private def canonicalDisplacement (da db du : ℝ) : Prop :=
  ∃ r s : ℝ, da = -s ∧ db = r - 2 * s ∧ du = s

private theorem canonicalDisplacement_iff {da du : ℝ} (db : ℝ) :
    canonicalDisplacement da db du ↔ da + du = 0 := by
  constructor
  · rintro ⟨r, s, ha, _, hu⟩
    linarith only [ha, hu]
  · intro h
    exact ⟨db + 2 * du, du, by linarith only [h], by linarith, rfl⟩

/-- **Canonical positive steady states.** Write $J=pab^2-qu$ for net binding flux.
The velocity is $(-J,kab^2-lb^2-2J,J)$. Its zeros are intersected with the
positive part of the affine stoichiometric space through $(T,0,0)$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified).
The example is derived here. -/
def canonicalFiber (k l p q T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | match x with
    | (a, b, u) => 0 < a ∧ 0 < b ∧ 0 < u ∧
      (∃ r s : ℝ, a - T = -s ∧ b = r - 2 * s ∧ u = s) ∧
      -(p * a * b ^ 2 - q * u) = 0 ∧
      k * a * b ^ 2 - l * b ^ 2 - 2 * (p * a * b ^ 2 - q * u) = 0 ∧
      p * a * b ^ 2 - q * u = 0}

private theorem canonical_constraints {k l p q T a b u : ℝ}
    (hx : (a, b, u) ∈ canonicalFiber k l p q T) :
    0 < a ∧ 0 < b ∧ k * a = l ∧ a + u = T ∧ p * a * b ^ 2 = q * u := by
  obtain ⟨ha, hb, _, hs, _, hd, hj⟩ := hx
  have hsum := (canonicalDisplacement_iff b).mp hs
  have hzero : (k * a - l) * b ^ 2 = 0 := by nlinarith only [hd, hj]
  have hlin := (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 2 hb.ne')
  exact ⟨ha, hb, sub_eq_zero.mp hlin, by linarith only [hsum], sub_eq_zero.mp hj⟩

/-- **At most one positive canonical steady state.** For every $k,l,p,q>0$ and
$T\in\mathbb R$, the positive steady-state fiber is empty or a singleton:
$ka=l$, $u=T-a$, and $pab^2=qu$ determine $a,u$ and then $b>0$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified).
The example is derived here. -/
theorem canonical_atMostOne (k l p q : {r : ℝ // 0 < r}) (T : ℝ) :
    (canonicalFiber k l p q T).Subsingleton := by
  rintro ⟨a, b, u⟩ hx ⟨a', b', u'⟩ hx'
  obtain ⟨ha, hb, hk, ht, hj⟩ := canonical_constraints hx
  obtain ⟨_, hb', hk', ht', hj'⟩ := canonical_constraints hx'
  have heqa : a = a' := mul_left_cancel₀ k.property.ne' (hk.trans hk'.symm)
  subst a'
  have hequ : u = u' := by linarith only [ht, ht']
  subst u'
  have hsq : b ^ 2 = b' ^ 2 :=
    mul_left_cancel₀ (mul_pos p.property ha).ne' (hj.trans hj'.symm)
  have hprod : (b - b') * (b + b') = 0 := by nlinarith only [hsq]
  have heqb := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (add_pos hb hb').ne')
  subst b'
  rfl

/-- **Failure of the smaller-class bound at $N=1$.** Every positive choice
of rates has at most one canonical state at each total $T$, but the core class
at $k=l=T=1$ contains both $(1,1)$ and $(1,2)$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified).
The example is derived here. -/
theorem strict_subclass_counterexample :
    (∀ (k l p q : {r : ℝ // 0 < r}) (T : ℝ), (canonicalFiber k l p q T).Subsingleton) ∧
      ¬ (coreFiber 1 1 1).Subsingleton := by
  refine ⟨canonical_atMostOne, ?_⟩
  intro h
  have heq := h (core_continuum 1 zero_lt_one) (core_continuum 2 (by norm_num))
  have hsnd := congrArg (Prod.snd : ℝ × ℝ → ℝ) heq
  norm_num at hsnd

end DomainsTest.Biology.SystemsBiology.IntermediatePersistence.Sharpness

namespace DomainsTest.Biology.SystemsBiology.IntermediatePersistence

open Finset Matrix Domains.Biology.SystemsBiology
open Domains.Biology.Dynamics.ComplexDetailedBalance (monomial)
open IntermediateKinetics IntermediateStructure

/-- **Enzyme complexes.**
The two core complexes are $E+S$ and $E+P$, in the species order $(E,S,P)$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
def enzyme (y : Bool) : Fin 3 → ℕ := if y then ![1, 0, 1] else ![1, 1, 0]

/-- **Enzyme binding rates.** The only input to $ES$ is the rate $k$ from $E+S$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
def bind (k : ℝ) : Matrix Unit Bool ℝ := Matrix.of fun _ y => if y then 0 else k

/-- **Enzyme exit rates.** The rates out of $ES$ are $b$ to $E+S$ and $p$ to $E+P$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
def unbind (b p : ℝ) : Matrix Bool Unit ℝ := Matrix.of fun y _ => if y then p else b

private theorem enzyme_in {k : ℝ} (hk : 0 < k) (i : Unit) : ∃ y, Feeds (bind k) 0 y i :=
  ⟨false, i, hk, .refl⟩

private theorem enzyme_out {b p : ℝ} (hp : 0 < p) : Exits (unbind b p) 0 :=
  fun i => ⟨i, .refl, true, hp⟩

private theorem enzyme_edge {k b p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    collapsed 0 (bind k) (unbind b p) 0 false true :=
  Or.inr ⟨(), ⟨(), hk, .refl⟩, hp⟩

private theorem enzyme_links {k b p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    Nat.card (Quot (collapsed 0 (bind k) (unbind b p) 0)) = 1 := by
  have hsub : Subsingleton (Quot (collapsed 0 (bind k) (unbind b p) 0)) := by
    constructor
    apply Quot.ind
    intro a
    apply Quot.ind
    intro d
    cases a <;> cases d <;>
      first | rfl | exact Quot.sound (enzyme_edge hk hp)
            | exact (Quot.sound (enzyme_edge hk hp)).symm
  exact Nat.card_of_subsingleton (Quot.mk _ false)

private def displacement (s : Fin 3) : ℝ := (enzyme true s : ℝ) - enzyme false s

private theorem enzyme_rank {k b p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    Module.finrank ℝ (network enzyme (collapsed 0 (bind k) (unbind b p) 0)).stoichiometricSubspace =
      1 := by
  have hne : displacement ≠ 0 := by
    intro h
    have hv := congrFun h (1 : Fin 3)
    norm_num [displacement, enzyme] at hv
  rw [← finrank_span_singleton (K := ℝ) hne]
  apply congrArg (fun W : Submodule ℝ (Fin 3 → ℝ) => Module.finrank ℝ W)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨a, d⟩, had⟩, rfl⟩
    apply Submodule.mem_span_singleton.mpr
    cases a <;> cases d
    · exact ⟨0, by ext; simp [network]⟩
    · exact ⟨1, by ext; simp [displacement, network]⟩
    · exact ⟨-1, by ext; simp [displacement, network]⟩
    · exact ⟨0, by ext; simp [network]⟩
  · apply Submodule.span_le.mpr
    rintro v (rfl : v = displacement)
    exact Submodule.subset_span ⟨⟨(false, true), enzyme_edge hk hp⟩, rfl⟩

/-- **Enzyme deficiencies.** The collapse and its extension both have $\delta=0$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
theorem enzymeDeficiencies {k b p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    deficiency enzyme (collapsed 0 (bind k) (unbind b p) 0) = 0 ∧
    deficiency (compositions enzyme) (extended 0 (bind k) (unbind b p) 0) = 0 := by
  have hcore : deficiency enzyme (collapsed 0 (bind k) (unbind b p) 0) = 0 := by
    rw [deficiency, enzyme_links hk hp, enzyme_rank hk hp]
    norm_num
  exact ⟨hcore, ((linkage_deficiency enzyme 0 _ _ _ (enzyme_in hk) (enzyme_out hp)).2).trans hcore⟩

/-- **Enzyme conservation laws.**
Restriction gives an isomorphism of the weight spaces for $E+S\rightleftharpoons
ES\to E+P$ and $E+S\to E+P$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
theorem enzymeLaws {k b p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    Nonempty (laws enzyme (collapsed 0 (bind k) (unbind b p) 0) ≃ₗ[ℝ]
      laws (compositions enzyme) (extended 0 (bind k) (unbind b p) 0)) :=
  ⟨lawEquiv enzyme 0 _ _ _ (enzyme_in hk) (enzyme_out hp)⟩

/-- **Enzyme rate formulas.**
The intermediate coefficient is $k/(b+p)$ and the catalytic core rate is $kp/(b+p)$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
theorem enzymeRates (k b p : ℝ) : mu (bind k) (unbind b p) 0 () false = k / (b + p) ∧
    effective 0 (bind k) (unbind b p) 0 true false = k * p / (b + p) := by
  simp [effective, mu, loss, Matrix.inv_subsingleton, bind, unbind, Matrix.mul_apply,
    div_eq_inv_mul, Ring.inverse_eq_inv, add_comm, mul_assoc, mul_comm, mul_left_comm]

/-- **Enzyme steady-state graph.**
A stationary state projects to a core stationary state and has $u=\mu m(c)$;
conversely these equations give stationarity.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
theorem enzymeSteady {k b p : ℝ} (hb : 0 < b) (hp : 0 < p) {c : Fin 3 → ℝ} {u : Unit → ℝ} :
    (extensionCoreField enzyme 0 (bind k) (unbind b p) c u = 0 ∧
      (bind k) *ᵥ (monomial c ∘ enzyme) - loss (unbind b p) 0 *ᵥ u = 0) ↔
      speciesFlux enzyme (drift (effective 0 (bind k) (unbind b p) 0) (monomial c ∘ enzyme)) = 0 ∧
        u = mu (bind k) (unbind b p) 0 *ᵥ (monomial c ∘ enzyme) := by
  apply steady_iff (Y := enzyme) (K := 0) (B := bind k) _ _ (enzyme_out hp)
  · rintro (_ | _) _ <;> first | exact hb.le | exact hp.le
  · intro _ _
    rfl

-- With no exit to the core, the internal transfer terms cancel in the summed balance.
/-- **Trapped positive inflow.**
When $ka>0$, summing the two intermediate balances gives $ka$, ruling out
stationarity.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
theorem trappedInflow {a k h j u v : ℝ} (ha : 0 < a) (hk : 0 < k) :
    ¬ (k * a - h * u + j * v = 0 ∧ h * u - j * v = 0) := by
  rintro ⟨h₁, h₂⟩
  linarith only [h₁, h₂, mul_pos hk ha]

-- A closed, unfed two-cycle has a nonzero intermediate law whose core restriction is zero.
/-- **Isolated intermediate pool.** The total $u+v$ is constant in the closed two-cycle.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
theorem isolatedPool : ∃ w : Bool → ℝ, w ≠ 0 ∧ ∀ (u v h j : ℝ),
    w false * (j * v - h * u) + w true * (h * u - j * v) = 0 := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro u v h j
  simp

/-- **Internal two-cycle.**
The two transfer rates are $h$ forwards and $j$ backwards, with zero diagonal.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
def cycleH (h j : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun dst src => if dst = src then 0 else if dst then h else j

-- A positive input to the closed cycle makes the intermediate sum increase at rate k a.
/-- **No stationary concentration in the trapping block.**
With $ka>0$ the actual intermediate vector $Bm-Mu$ cannot vanish.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
theorem trappedIntermediateEquations (a k h j : ℝ) (ha : 0 < a) (hk : 0 < k) (u : Bool → ℝ) :
    (fun b : Bool => if b then 0 else k * a) -
      loss (0 : Matrix Unit Bool ℝ) (cycleH h j) *ᵥ u ≠ 0 := by
  intro hzero
  have hs := congrArg (fun v : Bool → ℝ => v true + v false) hzero
  simp [loss, cycleH, Matrix.mulVec, dotProduct, Matrix.diagonal_apply] at hs
  linarith only [hs, mul_pos hk ha]

-- If the cycle is completely disjoint, both intermediate weights are one and all core weights zero.
/-- **Extra law with zero core weights.**
On the isolated two-cycle the weights $(0;1,1)$ give a nonzero law restricting to
zero on the core.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–5)][feliu2013simplifying] (not read; unverified). -/
theorem isolatedNonrestrictingLaw (h j : ℝ) :
    Sum.elim (0 : Unit → ℝ) (1 : Bool → ℝ) ∈ laws (compositions (fun _ _ : Unit => 1))
      (extended (0 : Matrix Unit Unit ℝ) 0 0 (cycleH h j)) ∧
    (Sum.elim (0 : Unit → ℝ) (1 : Bool → ℝ)) ≠ 0 := by
  constructor
  · rintro (a | i) (b | z) hab <;>
      simp_all [extended, value, compositions, Pi.single_apply, apply_ite]
  · intro hz
    have hb := congrFun hz (.inr false)
    norm_num at hb

attribute [inherit_doc cycleH] cycleH.eq_1
attribute [inherit_doc enzyme] enzyme.eq_1
attribute [inherit_doc bind] bind.eq_1
attribute [inherit_doc unbind] unbind.eq_1

end DomainsTest.Biology.SystemsBiology.IntermediatePersistence
