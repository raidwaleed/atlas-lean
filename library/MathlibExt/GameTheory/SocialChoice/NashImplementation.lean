/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
public import MathlibExt.Order.Preference
public import Mathlib.Data.Set.Image

/-!
# Social choice correspondences, mechanisms and Nash implementation

A planner wants an outcome that depends on the agents' preferences, but only the agents know them.
Can the planner design a game whose pure-equilibrium outcomes are exactly the outcomes it wants?
This module sets up the question: social choice correspondences with Maskin monotonicity and no
veto power, mechanisms, their Nash equilibria, and Nash implementation.

* `lowerContour`: the alternatives that an ordering ranks at most as high as a given one.
* `SocialChoiceCorrespondence`: a nonempty set of chosen alternatives at each profile of a domain.
* `IsMaskinMonotonic`: an alternative chosen at a profile stays chosen when no agent's lower
  contour set at it shrinks.
* `HasNoVetoPower`: an alternative that all agents but one rank highest is chosen.
* `Mechanism`: a nonempty set of messages for each agent and an outcome function.
* `IsNashEquilibrium`: no agent gains, at the given profile, by changing only their message.
* `NashImplements`, `IsNashImplementable`: the Nash equilibrium outcomes of the mechanism at each
  profile of the domain are the chosen alternatives.
* `rel_refl`, `mem_lowerContour_self`: a preference is reflexive, so an alternative lies in its
  own lower contour set.
* `ofStrict`, `ofStrict_injective`, `strictDomain`, `SocialChoiceCorrespondence.ofSCF`: the
  preference of a strict total order, the domain of strict profiles and the correspondence of a
  social choice function on it.
* `isMaskinMonotonic_ofSCF_iff`: a social choice function on strict profiles is Maskin monotonic
  in the sense of `GibbardSatterthwaite` if and only if its correspondence is.

**Reading.** A preference is a complete and transitive relation, so it may have indifferences, and
a correspondence may choose several alternatives. Message sets are types of a fixed universe, a
parameter of `IsNashImplementable`. On strict profiles, a lower contour set at the preference of a
strict order is the alternative itself with those ranked below it, so the two notions of Maskin
monotonicity agree.

## References

* E. Maskin, Nash equilibrium and welfare optimality, Review of Economic Studies 66 (1999).
* E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice and Welfare,
  Volume 1, North-Holland (2002).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.NashImplementation

universe u v w

open MathlibExt.Economics (Preference)

variable {N : Type v} {A : Type u}

/-- **The lower contour set $L(a, \succsim)$ of an alternative $a$ at a preference $\succsim$ is the
set of the alternatives $b$ with $a \succsim b$.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
def lowerContour (a : A) (r : Preference A) : Set A :=
  {b | r.R a b}

/-- **A social choice correspondence on a domain $\mathcal D$ of profiles of preferences assigns to
each profile $R$ a set $F(R)$ of alternatives, nonempty at every profile of $\mathcal D$.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
structure SocialChoiceCorrespondence (D : Set (N → Preference A)) where
  /-- The set $F(R)$ of the alternatives chosen at the profile $R$. -/
  F : (N → Preference A) → Set A
  /-- Some alternative is chosen at every profile of the domain. -/
  nonempty : ∀ R ∈ D, (F R).Nonempty

variable {D : Set (N → Preference A)}

/-- **A social choice correspondence $F$ on a domain $\mathcal D$ is Maskin monotonic when, for all
profiles $R, R' \in \mathcal D$ and every $a \in F(R)$, if $L(a, R_i) \subseteq L(a, R'_i)$ for
every agent $i$, then $a \in F(R')$.**

Source: in substance, E. Maskin, Nash equilibrium and welfare optimality, Review of Economic Studies
66 (1999). Introduced here as notation. -/
def IsMaskinMonotonic (F : SocialChoiceCorrespondence D) : Prop :=
  ∀ R ∈ D, ∀ R' ∈ D, ∀ a ∈ F.F R,
    (∀ i, lowerContour a (R i) ⊆ lowerContour a (R' i)) → a ∈ F.F R'

/-- **A social choice correspondence $F$ on a domain $\mathcal D$ has no veto power when, for every
profile $R \in \mathcal D$, every alternative $a$ and every agent $i$, if $a \mathrel{R_j} b$ for
every alternative $b$ and every agent $j \ne i$, then $a \in F(R)$.**

Source: in substance, E. Maskin, Nash equilibrium and welfare optimality, Review of Economic Studies
66 (1999). Introduced here as notation. -/
def HasNoVetoPower (F : SocialChoiceCorrespondence D) : Prop :=
  ∀ R ∈ D, ∀ (a : A) (i : N), (∀ j, j ≠ i → ∀ b, (R j).R a b) → a ∈ F.F R

/-- **A mechanism for a set $N$ of agents and a set $A$ of alternatives is a nonempty set $M_i$ of
messages for every agent $i$, all in one universe, with an outcome function $g$ from the message
profiles $\prod_i M_i$ to $A$.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
structure Mechanism (N : Type v) (A : Type u) where
  /-- The messages $M_i$ of each agent $i$. -/
  M : N → Type w
  /-- Every agent has a message. -/
  nonempty : ∀ i, Nonempty (M i)
  /-- The outcome function $g$. -/
  g : ((i : N) → M i) → A

/-! ### Strict profiles and social choice functions -/

open GibbardSatterthwaiteWanted

/-- **The preference of a strict total order $\succ$ is the relation with $a \succsim b$ when
$a = b$ or $a \succ b$.**

Source: introduced here as notation. -/
def ofStrict (P : StrictTotalOrder A) : Preference A where
  R a b := a = b ∨ P.lt a b
  complete a b := by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    · rcases P.total h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
  trans {a b c} hab hbc := by
    rcases hab with rfl | hab <;> rcases hbc with rfl | hbc
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (P.trans hab hbc)

/-- **Distinct strict total orders have distinct preferences.**

Source: derived here. -/
theorem ofStrict_injective :
    Function.Injective (ofStrict : StrictTotalOrder A → Preference A) := by
  intro P Q h
  have hlt : ∀ a b, P.lt a b ↔ Q.lt a b := fun a b => by
    have hrel : a = b ∨ P.lt a b ↔ a = b ∨ Q.lt a b := by
      change (ofStrict P).R a b ↔ (ofStrict Q).R a b
      rw [h]
    constructor
    · intro hp
      rcases hrel.1 (Or.inr hp) with rfl | hq
      · exact absurd hp (P.irrefl a)
      · exact hq
    · intro hq
      rcases hrel.2 (Or.inr hq) with rfl | hp
      · exact absurd hq (Q.irrefl a)
      · exact hp
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  exact propext (hlt a b)

/-- **The domain of strict profiles consists of the profiles of preferences of strict total orders,
one for each agent.**

Source: introduced here as notation. -/
def strictDomain (N : Type v) (A : Type u) : Set (N → Preference A) :=
  Set.range fun (p : Profile A N) (i : N) => ofStrict (p i)

/-- **The social choice correspondence of a social choice function $f$ on strict profiles chooses
the single alternative $f(p)$ at the profile of preferences of a strict profile $p$.**

Source: introduced here as notation. -/
def SocialChoiceCorrespondence.ofSCF (f : SocialChoiceFunction A N) :
    SocialChoiceCorrespondence (strictDomain N A) where
  F R := {a | ∃ p : Profile A N, (fun i => ofStrict (p i)) = R ∧ f p = a}
  nonempty := by
    rintro R ⟨p, rfl⟩
    exact ⟨f p, p, rfl, rfl⟩

-- Profiles of preferences of strict orders determine the strict profiles.
private theorem profile_eq {p q : Profile A N}
    (h : (fun i => ofStrict (p i)) = fun i => ofStrict (q i)) : p = q :=
  funext fun i => ofStrict_injective (congrFun h i)

/-- **A social choice function $f$ on strict profiles has $f(q) = f(p)$ for all strict profiles
$p, q$ such that every alternative ranked below $f(p)$ by an agent at $p$ is ranked below $f(p)$ by
that agent at $q$ if and only if its social choice correspondence on the domain of strict profiles
is Maskin monotonic.**

Source: derived here. -/
theorem isMaskinMonotonic_ofSCF_iff (f : SocialChoiceFunction A N) :
    IsMaskinMonotonic (SocialChoiceCorrespondence.ofSCF f) ↔ IsMaskinMonotone f := by
  constructor
  · intro h p q hpq
    obtain ⟨q', hq', hfq'⟩ := h _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ (f p) ⟨p, rfl, rfl⟩ fun i b hb => by
      rcases hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr (hpq i b hb)
    rw [← profile_eq hq', hfq']
  · rintro h R ⟨p, rfl⟩ R' ⟨q, rfl⟩ a ⟨p', hp', rfl⟩ hL
    obtain rfl := profile_eq hp'
    refine ⟨q, rfl, h p' q fun i b hb => ?_⟩
    rcases hL i (Or.inr hb) with hab | hab
    · rw [← hab] at hb
      exact absurd hb ((p' i).irrefl _)
    · exact hab


variable [DecidableEq N]

/-- **For a set of agents with decidable equality, a message profile $m$ is a Nash equilibrium of
a mechanism with outcome function $g$ at a profile $R$ of preferences
when $g(m) \mathrel{R_i} g(m'_i, m_{-i})$ for every agent $i$ and every message $m'_i$ of $i$,
where $(m'_i, m_{-i})$ is $m$ with $m_i$ replaced by $m'_i$: no
agent gains by changing only their own message.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
def IsNashEquilibrium (Γ : Mechanism.{u, v, w} N A) (R : N → Preference A) (m : (i : N) → Γ.M i) :
    Prop :=
  ∀ (i : N) (m' : Γ.M i), (R i).R (Γ.g m) (Γ.g (Function.update m i m'))

/-- **For a set of agents with decidable equality, a mechanism Nash implements a social choice
correspondence $F$ on a domain $\mathcal D$ when,
at every profile $R \in \mathcal D$, the outcomes of the Nash equilibria of the mechanism at $R$ are
exactly the alternatives of $F(R)$.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
def NashImplements (Γ : Mechanism.{u, v, w} N A) (F : SocialChoiceCorrespondence D) : Prop :=
  ∀ R ∈ D, Γ.g '' {m | IsNashEquilibrium Γ R m} = F.F R

/-- **For a set of agents with decidable equality, a social choice correspondence is Nash
implementable, with messages in a given universe, when
some mechanism with messages in that universe Nash implements it.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
def IsNashImplementable (F : SocialChoiceCorrespondence D) : Prop :=
  ∃ Γ : Mechanism.{u, v, w} N A, NashImplements Γ F

/-- **Every preference is reflexive: $a \succsim a$ for every alternative $a$.**

Source: derived here. -/
theorem rel_refl (r : Preference A) (a : A) : r.R a a := by
  let : Std.Total r.R := ⟨r.complete⟩
  exact refl_of r.R a

/-- **Every alternative lies in its own lower contour set at every preference.**

Source: derived here. -/
theorem mem_lowerContour_self (a : A) (r : Preference A) : a ∈ lowerContour a r :=
  rel_refl r a

end MathlibExt.GameTheory.SocialChoice.NashImplementation
