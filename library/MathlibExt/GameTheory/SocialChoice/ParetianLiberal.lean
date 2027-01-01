/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

/-!
# Sen's impossibility of a Paretian liberal

Orderings, strict parts, social decision functions on the unrestricted domain, the weak Pareto
principle, decisiveness and minimal liberalism, and Sen's theorem that no social decision function
satisfies both the weak Pareto principle and minimal liberalism. The proof follows the three cases
of the two decisive pairs: they coincide, they share one alternative, or they are disjoint. In each
case a profile of orderings, given by rank functions on the named alternatives, makes the social
strict preference asymmetric in both directions or cyclic.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.GameTheory.WelfareRightsAggregationWanted

/-- Ordering: a complete and transitive relation. -/
def IsOrdering {X : Type*} (R : X → X → Prop) : Prop :=
  (∀ x y, R x y ∨ R y x) ∧ ∀ x y z, R x y → R y z → R x z

/-- Strict part of a relation: x is related to y but y is not related to x. -/
def StrictPart {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ¬ R y x

/-- Social decision function on the unrestricted domain: at every profile of orderings the social
relation is reflexive and complete and its strict part has no cycle. -/
def IsSocialDecisionFunction {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∀ R : Fin n → X → X → Prop, (∀ i, IsOrdering (R i)) →
    (∀ x, f R x x) ∧ (∀ x y, f R x y ∨ f R y x) ∧
      ∀ x, ¬ Relation.TransGen (StrictPart (f R)) x x

/-- Weak Pareto principle: unanimous strict preference gives strict social preference. -/
def SatisfiesWeakParetoSDF {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∀ R : Fin n → X → X → Prop, (∀ i, IsOrdering (R i)) →
    ∀ x y, (∀ i, StrictPart (R i) x y) → StrictPart (f R) x y

/-- Individual i is decisive over the pair of distinct alternatives x, y: i's strict preference
between them, in either direction, becomes the strict social preference. -/
def IsDecisiveOver {X : Type*} {n : ℕ} (f : (Fin n → X → X → Prop) → X → X → Prop)
    (i : Fin n) (x y : X) : Prop :=
  x ≠ y ∧ ∀ R : Fin n → X → X → Prop, (∀ j, IsOrdering (R j)) →
    (StrictPart (R i) x y → StrictPart (f R) x y) ∧
      (StrictPart (R i) y x → StrictPart (f R) y x)

/-- Minimal liberalism: two distinct individuals are each decisive over some pair. -/
def SatisfiesMinimalLiberalism {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∃ j k : Fin n, j ≠ k ∧ ∃ x y z w : X, IsDecisiveOver f j x y ∧ IsDecisiveOver f k z w

-- The ordering of `X` that ranks alternatives by `r`, a higher rank being better.
private def rankRel {X : Type*} (r : X → ℕ) : X → X → Prop := fun a b => r b ≤ r a

private theorem isOrdering_rankRel {X : Type*} (r : X → ℕ) : IsOrdering (rankRel r) :=
  ⟨fun a b => le_total (r b) (r a), fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩

private theorem strictPart_rankRel {X : Type*} {r : X → ℕ} {a b : X} :
    StrictPart (rankRel r) a b ↔ r b < r a := by
  simp only [StrictPart, rankRel, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

-- The profile in which `j` ranks by `rj`, `k` by `rk` and everyone else by `ro`.
private def profile {X : Type*} {n : ℕ} (j k : Fin n) (rj rk ro : X → ℕ) :
    Fin n → X → X → Prop :=
  fun i => rankRel (if i = j then rj else if i = k then rk else ro)

private theorem isOrdering_profile {X : Type*} {n : ℕ} (j k : Fin n) (rj rk ro : X → ℕ)
    (i : Fin n) : IsOrdering (profile j k rj rk ro i) :=
  isOrdering_rankRel _

private theorem profile_left {X : Type*} {n : ℕ} (j k : Fin n) (rj rk ro : X → ℕ) :
    profile j k rj rk ro j = rankRel rj := by
  simp [profile]

private theorem profile_right {X : Type*} {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (rj rk ro : X → ℕ) : profile j k rj rk ro k = rankRel rk := by
  simp [profile, Ne.symm hjk]

-- Everyone strictly prefers `a` to `b` when all three rank functions do.
private theorem strictPart_profile {X : Type*} {n : ℕ} (j k : Fin n) {rj rk ro : X → ℕ}
    {a b : X} (hj : rj b < rj a) (hk : rk b < rk a) (ho : ro b < ro a) (i : Fin n) :
    StrictPart (profile j k rj rk ro i) a b := by
  unfold profile
  split_ifs <;> exact strictPart_rankRel.2 ‹_›

private theorem IsDecisiveOver.symm {X : Type*} {n : ℕ}
    {f : (Fin n → X → X → Prop) → X → X → Prop} {i : Fin n} {x y : X}
    (h : IsDecisiveOver f i x y) : IsDecisiveOver f i y x :=
  ⟨h.1.symm, fun R hR => ⟨(h.2 R hR).2, (h.2 R hR).1⟩⟩

-- Both individuals decisive over the same pair.
private theorem false_of_same_pair {X : Type*} {n : ℕ}
    {f : (Fin n → X → X → Prop) → X → X → Prop} {j k : Fin n} (hjk : j ≠ k) {a b : X}
    (hj : IsDecisiveOver f j a b) (hk : IsDecisiveOver f k a b) : False := by
  classical
  let rj : X → ℕ := fun t => if t = a then 2 else if t = b then 1 else 0
  let rk : X → ℕ := fun t => if t = b then 2 else if t = a then 1 else 0
  let R := profile j k rj rk rj
  have hab : a ≠ b := hj.1
  have h₁ : StrictPart (f R) a b := (hj.2 R (isOrdering_profile j k rj rk rj)).1 (by
    rw [show R j = rankRel rj from profile_left j k rj rk rj, strictPart_rankRel]
    simp [rj, hab.symm])
  have h₂ : StrictPart (f R) b a := (hk.2 R (isOrdering_profile j k rj rk rj)).2 (by
    rw [show R k = rankRel rk from profile_right hjk rj rk rj, strictPart_rankRel]
    simp [rk, hab])
  exact h₁.2 h₂.1

-- `j` decisive over `{a, b}` and `k` over `{b, c}`, with `a, b, c` distinct.
private theorem false_of_shared {X : Type*} {n : ℕ}
    {f : (Fin n → X → X → Prop) → X → X → Prop} (hf : IsSocialDecisionFunction f)
    (hP : SatisfiesWeakParetoSDF f) {j k : Fin n} (hjk : j ≠ k) {a b c : X}
    (hac : a ≠ c) (hj : IsDecisiveOver f j a b) (hk : IsDecisiveOver f k b c) : False := by
  classical
  have hab : a ≠ b := hj.1
  have hbc : b ≠ c := hk.1
  -- `j`: c > a > b; `k`: b > c > a; others: c > a > b.
  let rj : X → ℕ := fun t => if t = c then 3 else if t = a then 2 else if t = b then 1 else 0
  let rk : X → ℕ := fun t => if t = b then 3 else if t = c then 2 else if t = a then 1 else 0
  let R := profile j k rj rk rj
  have hR := isOrdering_profile j k rj rk rj
  have h₁ : StrictPart (f R) a b := (hj.2 R hR).1 (by
    rw [show R j = rankRel rj from profile_left j k rj rk rj, strictPart_rankRel]
    simp [rj, hab.symm, hac, hbc])
  have h₂ : StrictPart (f R) b c := (hk.2 R hR).1 (by
    rw [show R k = rankRel rk from profile_right hjk rj rk rj, strictPart_rankRel]
    simp [rk, hbc.symm])
  have h₃ : StrictPart (f R) c a := hP R hR c a (strictPart_profile j k
    (by simp [rj, hac])
    (by simp [rk, hab, hac, hbc.symm])
    (by simp [rj, hac]))
  exact (hf R hR).2.2 a (.tail (.tail (.single h₁) h₂) h₃)

-- `j` decisive over `{a, b}` and `k` over `{c, d}`, with `a, b, c, d` distinct.
private theorem false_of_disjoint {X : Type*} {n : ℕ}
    {f : (Fin n → X → X → Prop) → X → X → Prop} (hf : IsSocialDecisionFunction f)
    (hP : SatisfiesWeakParetoSDF f) {j k : Fin n} (hjk : j ≠ k) {a b c d : X}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hj : IsDecisiveOver f j a b) (hk : IsDecisiveOver f k c d) : False := by
  classical
  have hab : a ≠ b := hj.1
  have hcd : c ≠ d := hk.1
  -- `j` and the others: d > a > b > c; `k`: b > c > d > a.
  let rj : X → ℕ := fun t =>
    if t = d then 4 else if t = a then 3 else if t = b then 2 else if t = c then 1 else 0
  let rk : X → ℕ := fun t =>
    if t = b then 4 else if t = c then 3 else if t = d then 2 else if t = a then 1 else 0
  let R := profile j k rj rk rj
  have hR := isOrdering_profile j k rj rk rj
  have h₁ : StrictPart (f R) a b := (hj.2 R hR).1 (by
    rw [show R j = rankRel rj from profile_left j k rj rk rj, strictPart_rankRel]
    simp [rj, hab.symm, had, hbd])
  have h₂ : StrictPart (f R) b c := hP R hR b c (strictPart_profile j k
    (by simp [rj, hab.symm, hac.symm, hbc.symm, hbd, hcd])
    (by simp [rk, hbc.symm])
    (by simp [rj, hab.symm, hac.symm, hbc.symm, hbd, hcd]))
  have h₃ : StrictPart (f R) c d := (hk.2 R hR).1 (by
    rw [show R k = rankRel rk from profile_right hjk rj rk rj, strictPart_rankRel]
    simp [rk, hbc.symm, hbd.symm, hcd.symm])
  have h₄ : StrictPart (f R) d a := hP R hR d a (strictPart_profile j k
    (by simp [rj, had])
    (by simp [rk, hab, hac, had, hbd.symm, hcd.symm])
    (by simp [rj, had]))
  exact (hf R hR).2.2 a (.tail (.tail (.tail (.single h₁) h₂) h₃) h₄)

/-- **Sen's impossibility of a Paretian liberal.** Let $n$ be a natural number, with individuals
$1,\dots,n$, and let $X$ be a set of alternatives. An ordering of $X$ is a complete and transitive
relation on $X$; the strict part $P$ of a relation $R$ is given by $x\,P\,y$ iff $x\,R\,y$ and not
$y\,R\,x$; and a profile of orderings is a tuple $R=(R_1,\dots,R_n)$ of orderings of $X$, with
strict parts $P_i$.

Sen (1970, Section II, Theorem II; not read; unverified) states that no social decision function on
the unrestricted domain satisfies both the weak Pareto principle and minimal liberalism. The
statement to prove here: there is no rule $f$ assigning a relation $R^f$ on $X$, with strict part
$P^f$, to every tuple $R$ of relations on $X$ such that all three of the following hold:

1. for every profile $R$ of orderings, $R^f$ is reflexive and complete and $P^f$ is acyclic: there
   are no $k\ge 1$ and $x_1,\dots,x_k\in X$ with $x_1\,P^f\,x_2\,P^f\cdots P^f\,x_k\,P^f\,x_1$;
2. (weak Pareto) for every profile $R$ of orderings and all $x,y\in X$, if $x\,P_i\,y$ for every
   individual $i$, then $x\,P^f\,y$;
3. (minimal liberalism) there are individuals $j\ne k$ and alternatives $x\ne y$ and $z\ne w$ such
   that, for every profile $R$ of orderings, $x\,P_j\,y$ implies $x\,P^f\,y$, $y\,P_j\,x$ implies
   $y\,P^f\,x$, $z\,P_k\,w$ implies $z\,P^f\,w$, and $w\,P_k\,z$ implies $w\,P^f\,z$.

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614, Section II, Theorem II and its proof
(p. 154 onward) (not read; unverified) -/
theorem sen_impossibility_paretian_liberal {X : Type*} {n : ℕ} :
    ¬ ∃ f : (Fin n → X → X → Prop) → X → X → Prop,
      IsSocialDecisionFunction f ∧ SatisfiesWeakParetoSDF f ∧ SatisfiesMinimalLiberalism f := by
  rintro ⟨f, hf, hP, j, k, hjk, x, y, z, w, hj, hk⟩
  have hxy : x ≠ y := hj.1
  have hzw : z ≠ w := hk.1
  by_cases hzx : z = x
  · subst hzx
    by_cases hwy : w = y
    · subst hwy; exact false_of_same_pair hjk hj hk
    · exact false_of_shared hf hP hjk (Ne.symm hwy) hj.symm hk
  by_cases hzy : z = y
  · subst hzy
    by_cases hwx : w = x
    · subst hwx; exact false_of_same_pair hjk hj hk.symm
    · exact false_of_shared hf hP hjk (Ne.symm hwx) hj hk
  by_cases hwx : w = x
  · subst hwx
    exact false_of_shared hf hP hjk (Ne.symm hzy) hj.symm hk.symm
  by_cases hwy : w = y
  · subst hwy
    exact false_of_shared hf hP hjk (Ne.symm hzx) hj hk.symm
  exact false_of_disjoint hf hP hjk (Ne.symm hzx) (Ne.symm hwx) (Ne.symm hzy) (Ne.symm hwy) hj hk

end WantedExt.GameTheory.WelfareRightsAggregationWanted
