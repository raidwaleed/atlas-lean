/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.LinkageClass
public import Mathlib.Logic.Relation
import Domains.Biology.Dynamics.ComplexBalanced
import Domains.Biology.Dynamics.DeficiencyOne
import Domains.Biology.Dynamics.DeficiencyZero.RankIdentities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Feinberg's deficiency-one theorem

This module proves **Feinberg's deficiency-one theorem** (Feinberg 1987, Theorem 6.2.1;
Feinberg 1995; Johnston 2016, Theorem 2.2) for finite mass-action chemical reaction networks
`N : ReactionNetwork S ρ`:

1. **Uniqueness (`eq_of_pos_steadyState`)**: if each linkage class $\theta$ contains a unique
   terminal strong linkage class, satisfies $\delta_\theta \le 1$, and $\sum_\theta \delta_\theta =
   \delta$, then for every choice of positive rate constants $k$, every positive stoichiometric
   compatibility class contains at most one positive steady state.
2. **Existence and uniqueness in the weakly reversible case
   (`existsUnique_pos_steadyState_of_isWeaklyReversible`)**: if moreover $N$ is weakly reversible,
   then for every choice of positive rate constants $k$ and every positive reference state $x_0$,
   there is a unique positive steady state $x$ with $x - x_0 \in \mathcal{S}$.

## Proof structure

1. **Decoupling**: by `Domains.Biology.Dynamics.DeficiencyOne`, $\sum_\theta \delta_\theta = \delta$
   is equivalent to independence of the linkage-class stoichiometric subspaces
   $\mathcal{S} = \bigoplus_\theta \mathcal{S}_\theta$, so $N.\text{massActionField}\, k\, x = 0$
   iff every linkage-class field vanishes.
2. **Laplacian kernel structure**: on a linkage class $\theta$ with a unique terminal strong
   linkage class $T_\theta$, the kinetic Laplacian $A_k^\theta$ has a one-dimensional kernel
   spanned by a nonnegative vector $\psi_\theta$ strictly positive on $T_\theta$ and zero outside
   $T_\theta$; every kernel vector has constant sign and $\operatorname{im}(A_k^\theta) =
   \Delta_\theta$.
3. **Uniqueness via upper-level cuts**: for two positive steady states $x, y$ of $\theta$,
   reweighting by $y$ gives $L_y u = \alpha g_\theta$ and $L_y \mathbf{1} = \beta g_\theta$ with
   $u_c = x^c / y^c = e^{\langle c, \mu \rangle}$ and
   $g_\theta \in \ker Y_\theta \cap \Delta_\theta$.
   If $\mu = \log(x/y)$ is not constant on $\theta$, either $\alpha - t\beta$ has a root in
   $(\min u, \max u)$ (contradicting constant sign of $\ker L_y$) or it has constant sign on
   $(\min u, \max u)$, forcing all upper-level partial sums $\sum_{c \in U_j} (g_\theta)_c$ to have
   the same strict sign and contradicting $\sum_c (g_\theta)_c \langle c, \mu \rangle = 0$.
   Hence $\mu \in \mathcal{S}^\perp$, and Birch's uniqueness theorem yields $x = y$.
4. **Existence via 1D IVT + Birch's theorem**: when $N$ is weakly reversible, $\psi_\theta > 0$
   everywhere on $\theta$. For $\delta_\theta = 1$, picking $A_k^\theta u_\theta = g_\theta$
   centered so $w_\theta(\alpha) = \psi_\theta + \alpha u_\theta > 0$ on $(-R, R)$, boundary flux
   estimates give $\sum_{c \in Z_+} (g_\theta)_c > 0$ and $\sum_{c \in Z_-} (g_\theta)_c < 0$, so
   $F_\theta(\alpha) = \sum_c (g_\theta)_c \log(\psi_\theta(c) + \alpha u_\theta(c))$ changes sign
   on $(-R, R)$ and vanishes at some $\alpha^* \in (-R, R)$ by the intermediate value theorem.
   Gluing the resulting per-linkage-class log solutions across $\mathcal{S} = \bigoplus_\theta
   \mathcal{S}_\theta$ produces one positive steady state $x^*$, and Birch's existence theorem
   transports it into every positive stoichiometric compatibility class $x_0 + \mathcal{S}$.

## References

* M. Feinberg, "Chemical reaction network structure and the stability of complex isothermal
  reactors — I. The deficiency zero and deficiency one theorems", *Chem. Eng. Sci.* 42 (1987)
  2229–2268, Section 6.2, Theorem 6.2.1.
* M. Feinberg, "The existence and uniqueness of steady states for a class of chemical reaction
  networks", *Arch. Rational Mech. Anal.* 132 (1995) 311–370.
* M. D. Johnston, "A linear programming approach to dynamical equivalence, linear conjugacy,
  and the Deficiency One Theorem", *J. Math. Chem.* 54 (2016) 1612–1631, Theorem 2.2.
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- A complex lies in a terminal strong linkage class: every complex reachable from it along a
directed path of reactions reaches it back. -/
def IsTerminalComplex (c : S → ℕ) : Prop :=
  ∀ c', Relation.ReflTransGen N.Reacts c c' → Relation.ReflTransGen N.Reacts c' c

/-- Each linkage class contains exactly one terminal strong linkage class: it contains a complex
of a terminal strong linkage class, and any two such complexes in it are linked by a directed path
of reactions (so they lie in the same strong linkage class). -/
def OneTerminalClassPerLinkageClass : Prop :=
  ∀ θ : N.linkageGraph.ConnectedComponent,
    (∃ c ∈ θ.supp, IsTerminalComplex N c.1) ∧
      ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp,
        IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
          Relation.ReflTransGen N.Reacts c.1 c'.1

section PrivateHelpers

open Finset Module Matrix

/-! ### Section 1: Linkage-class kinetic Laplacian, complex space, and deficiency -/

/-- Source complex of a reaction belonging to linkage class `θ`, as an element of `θ.supp`. -/
private def lcSrc (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent)
    (r : {r // N.linkageClassOf r = θ}) : θ.supp :=
  ⟨⟨N.src r.1, ReactionNetwork.src_mem_complexes r.1⟩, r.2⟩

/-- Product complex of a reaction belonging to linkage class `θ`, as an element of `θ.supp`. -/
private def lcProd (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent)
    (r : {r // N.linkageClassOf r = θ}) : θ.supp :=
  ⟨⟨N.prod r.1, ReactionNetwork.prod_mem_complexes r.1⟩,
    (ReactionNetwork.linkageClassOf_prod r.1).trans r.2⟩

/-- Kinetic Laplacian matrix of linkage class `θ` with reaction weights `w : ρ → ℝ`. -/
private noncomputable def lcLaplacian [Fintype ρ] (N : ReactionNetwork S ρ)
    (θ : N.linkageGraph.ConnectedComponent) (w : ρ → ℝ) : Matrix θ.supp θ.supp ℝ := by
  classical
  exact Matrix.of fun c₁ c₂ =>
    ∑ r ∈ univ.filter (fun r => N.linkageClassOf r = θ),
      if N.src r = c₂.1.1 then
        w r * ((if N.prod r = c₁.1.1 then (1 : ℝ) else 0) -
               (if N.src r = c₁.1.1 then (1 : ℝ) else 0))
      else 0

/-- Complex-composition matrix `Y_θ : ℝ^(θ.supp) → ℝ^S` for linkage class `θ`. -/
private def lcY (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) :
    Matrix S θ.supp ℝ :=
  Matrix.of fun s c => (c.1.1 s : ℝ)

open Classical in
/-- Complex-space reaction span `Δ_θ ⊆ ℝ^(θ.supp)` for linkage class `θ`. -/
private noncomputable def lcDelta (N : ReactionNetwork S ρ)
    (θ : N.linkageGraph.ConnectedComponent) : Submodule ℝ (θ.supp → ℝ) :=
  Submodule.span ℝ (Set.range fun r : {r // N.linkageClassOf r = θ} =>
    (Pi.single (lcProd N θ r) (1 : ℝ) - Pi.single (lcSrc N θ r) 1 : θ.supp → ℝ))

open Classical in
private lemma lcLaplacian_mulVec_apply [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (w : ρ → ℝ) (v : θ.supp → ℝ) (c : θ.supp) :
    (lcLaplacian N θ w *ᵥ v) c =
      ∑ r : {r // N.linkageClassOf r = θ},
        w r.1 * v (lcSrc N θ r) *
          ((if lcProd N θ r = c then (1 : ℝ) else 0) -
           (if lcSrc N θ r = c then (1 : ℝ) else 0)) := by
  simp only [Matrix.mulVec, dotProduct, lcLaplacian, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_subtype (univ.filter fun r => N.linkageClassOf r = θ)
    (p := fun r => N.linkageClassOf r = θ) (fun r => by simp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (lcSrc N θ r)]
  · have hsrc : N.src r.1 = (lcSrc N θ r).1.1 := rfl
    have hp : (N.prod r.1 = c.1.1) ↔ (lcProd N θ r = c) :=
      ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg (fun z : θ.supp => z.1.1) h⟩
    have hs : ((lcSrc N θ r).1.1 = c.1.1) ↔ (lcSrc N θ r = c) :=
      ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg (fun z : θ.supp => z.1.1) h⟩
    simp only [hsrc, ↓reduceIte, hp, hs]
    ring
  · intro b _ hne
    have hneq : N.src r.1 ≠ b.1.1 := fun h => hne (Subtype.ext (Subtype.ext h)).symm
    simp [hneq]
  · intro h; exact absurd (mem_univ _) h

open Classical in
private lemma sum_lcLaplacian_mulVec_subset [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (w : ρ → ℝ) (v : θ.supp → ℝ) (U : Finset θ.supp) :
    ∑ c ∈ U, (lcLaplacian N θ w *ᵥ v) c =
      ∑ r : {r // N.linkageClassOf r = θ},
        w r.1 * v (lcSrc N θ r) *
          ((if lcProd N θ r ∈ U then (1 : ℝ) else 0) -
           (if lcSrc N θ r ∈ U then (1 : ℝ) else 0)) := by
  simp_rw [lcLaplacian_mulVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

private lemma sum_lcLaplacian_mulVec_univ [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (w : ρ → ℝ) (v : θ.supp → ℝ) :
    ∑ c : θ.supp, (lcLaplacian N θ w *ᵥ v) c = 0 := by
  rw [sum_lcLaplacian_mulVec_subset]
  simp

private lemma lcLaplacian_mulVec_mem_lcDelta [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (w : ρ → ℝ) (v : θ.supp → ℝ) :
    lcLaplacian N θ w *ᵥ v ∈ lcDelta N θ := by
  classical
  have h : lcLaplacian N θ w *ᵥ v =
      ∑ r : {r // N.linkageClassOf r = θ},
        (w r.1 * v (lcSrc N θ r)) •
          (Pi.single (lcProd N θ r) (1 : ℝ) - Pi.single (lcSrc N θ r) 1 : θ.supp → ℝ) := by
    funext c
    rw [lcLaplacian_mulVec_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, eq_comm]
  rw [h]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

private lemma lcY_mulVec_lcLaplacian_eq_linkageClassField [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (k : ρ → ℝ) (x : S → ℝ) :
    lcY N θ *ᵥ (lcLaplacian N θ k *ᵥ fun c => ∏ s, x s ^ c.1.1 s) =
      N.linkageClassField θ k x := by
  classical
  funext s
  simp only [ReactionNetwork.linkageClassField]
  change ∑ c : θ.supp, (c.1.1 s : ℝ) *
      (lcLaplacian N θ k *ᵥ fun c => ∏ s, x s ^ c.1.1 s) c = _
  simp_rw [lcLaplacian_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm,
    Finset.sum_subtype (univ.filter fun r => N.linkageClassOf r = θ)
      (p := fun r => N.linkageClassOf r = θ) (fun r => by simp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  trans ∑ c : θ.supp, (k r.1 * (∏ s', x s' ^ N.src r.1 s')) *
      ((if lcProd N θ r = c then (c.1.1 s : ℝ) else 0) -
       (if lcSrc N θ r = c then (c.1.1 s : ℝ) else 0))
  · refine Finset.sum_congr rfl fun c _ => ?_
    change (c.1.1 s : ℝ) * (k r.1 * (∏ s', x s' ^ N.src r.1 s') * _) = _
    by_cases h1 : lcProd N θ r = c <;> by_cases h2 : lcSrc N θ r = c <;>
      · simp only [h1, h2, ↓reduceIte]; ring
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [mem_univ, ↓reduceIte, lcProd, lcSrc]

private lemma lcLaplacian_reweight [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (k : ρ → ℝ) (y : S → ℝ) (v : θ.supp → ℝ) :
    lcLaplacian N θ (fun r => k r * ∏ s, y s ^ N.src r s) *ᵥ v =
      lcLaplacian N θ k *ᵥ (fun c => v c * ∏ s, y s ^ c.1.1 s) := by
  funext c
  simp only [lcLaplacian_mulVec_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [lcSrc]
  ring

private lemma exists_crossing_reaction
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (U : Finset θ.supp) (hU : U.Nonempty) (hUc : U ≠ univ) :
    ∃ r : {r // N.linkageClassOf r = θ},
      (lcSrc N θ r ∈ U ∧ lcProd N θ r ∉ U) ∨ (lcSrc N θ r ∉ U ∧ lcProd N θ r ∈ U) := by
  classical
  obtain ⟨a, ha⟩ := hU
  have hne : ∃ b : θ.supp, b ∉ U := by
    by_contra hall; push Not at hall
    exact hUc (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨b, hb⟩ := hne
  have hreach : θ.toSimpleGraph.Reachable a b := θ.connected_toSimpleGraph.preconnected a b
  obtain ⟨p⟩ := hreach
  suffices ∀ {x y : θ.supp} (q : θ.toSimpleGraph.Walk x y), x ∈ U → y ∉ U →
      ∃ u v : θ.supp, θ.toSimpleGraph.Adj u v ∧ u ∈ U ∧ v ∉ U by
    obtain ⟨u, v, hadj, hu, hv⟩ := this p ha hb
    change N.linkageGraph.Adj u.1 v.1 at hadj
    rw [ReactionNetwork.linkageGraph_adj] at hadj
    rcases hadj with ⟨_, ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩⟩
    · let r' : {r // N.linkageClassOf r = θ} :=
        ⟨r, ReactionNetwork.linkageClassOf_eq_of_src_mem u.2 hr1⟩
      have hs : lcSrc N θ r' = u := Subtype.ext (Subtype.ext hr1)
      have hp : lcProd N θ r' = v := Subtype.ext (Subtype.ext hr2)
      exact ⟨r', Or.inl ⟨hs.symm ▸ hu, hp.symm ▸ hv⟩⟩
    · let r' : {r // N.linkageClassOf r = θ} :=
        ⟨r, ReactionNetwork.linkageClassOf_eq_of_src_mem v.2 hr1⟩
      have hs : lcSrc N θ r' = v := Subtype.ext (Subtype.ext hr1)
      have hp : lcProd N θ r' = u := Subtype.ext (Subtype.ext hr2)
      exact ⟨r', Or.inr ⟨hs.symm ▸ hv, hp.symm ▸ hu⟩⟩
  intro x y q hx hy
  induction q with
  | nil => exact absurd hx hy
  | cons hadj q' ih =>
    rename_i u v w
    by_cases hv : v ∈ U
    · exact ih hv hy
    · exact ⟨u, v, hadj, hx, hv⟩

private lemma sum_lcLaplacian_mulVec_strict_neg [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    {w : ρ → ℝ} (hw : ∀ r, 0 < w r) {v : θ.supp → ℝ} {U : Finset θ.supp}
    (hU : U.Nonempty) (hUc : U ≠ univ)
    (hpos : ∀ c ∈ U, 0 < v c) (hneg : ∀ c, c ∉ U → v c < 0) :
    ∑ c ∈ U, (lcLaplacian N θ w *ᵥ v) c < 0 := by
  classical
  rw [sum_lcLaplacian_mulVec_subset]
  have hle : ∀ r ∈ (univ : Finset {r // N.linkageClassOf r = θ}),
      w r.1 * v (lcSrc N θ r) *
        ((if lcProd N θ r ∈ U then (1 : ℝ) else 0) -
         (if lcSrc N θ r ∈ U then (1 : ℝ) else 0)) ≤ 0 := by
    intro r _
    by_cases hs : lcSrc N θ r ∈ U <;> by_cases hp : lcProd N θ r ∈ U
    · simp [hs, hp]
    · simp only [hs, hp, ↓reduceIte, zero_sub, mul_neg, mul_one, Left.neg_nonpos_iff]
      exact mul_nonneg (hw r.1).le (hpos _ hs).le
    · simp only [hs, hp, ↓reduceIte, sub_zero, mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos (hw r.1).le (hneg _ hs).le
    · simp [hs, hp]
  obtain ⟨r₀, hr₀⟩ := exists_crossing_reaction N θ U hU hUc
  have hlt : w r₀.1 * v (lcSrc N θ r₀) *
      ((if lcProd N θ r₀ ∈ U then (1 : ℝ) else 0) -
       (if lcSrc N θ r₀ ∈ U then (1 : ℝ) else 0)) < 0 := by
    rcases hr₀ with ⟨hs, hp⟩ | ⟨hs, hp⟩
    · simp only [hs, hp, ↓reduceIte, zero_sub, mul_neg, mul_one, Left.neg_neg_iff]
      exact mul_pos (hw r₀.1) (hpos _ hs)
    · simp only [hs, hp, ↓reduceIte, sub_zero, mul_one]
      exact mul_neg_of_pos_of_neg (hw r₀.1) (hneg _ hs)
  exact neg_pos.mp (by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos' (fun r hr => neg_nonneg.mpr (hle r hr))
      ⟨r₀, mem_univ r₀, neg_pos.mpr hlt⟩)

private lemma finrank_lcDelta [Finite ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp] :
    finrank ℝ (lcDelta N θ) = Fintype.card θ.supp - 1 := by
  classical
  have hG : ∀ c c' : θ.supp, θ.toSimpleGraph.Adj c c' ↔
      c ≠ c' ∧ ∃ r : {r // N.linkageClassOf r = θ},
        (lcSrc N θ r = c ∧ lcProd N θ r = c') ∨ (lcSrc N θ r = c' ∧ lcProd N θ r = c) := by
    intro c c'
    change N.linkageGraph.Adj c.1 c'.1 ↔ _
    rw [ReactionNetwork.linkageGraph_adj]
    constructor
    · rintro ⟨hne, ⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩⟩
      · exact ⟨fun h => hne (congrArg Subtype.val h),
          ⟨r, ReactionNetwork.linkageClassOf_eq_of_src_mem c.2 hr⟩,
          .inl ⟨Subtype.ext (Subtype.ext hr), Subtype.ext (Subtype.ext hr')⟩⟩
      · exact ⟨fun h => hne (congrArg Subtype.val h),
          ⟨r, ReactionNetwork.linkageClassOf_eq_of_src_mem c'.2 hr⟩,
          .inr ⟨Subtype.ext (Subtype.ext hr), Subtype.ext (Subtype.ext hr')⟩⟩
    · rintro ⟨hne, r, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
      · exact ⟨fun h => hne (Subtype.ext h),
          .inl ⟨r.1, congrArg (fun z : θ.supp => z.1.1) hs,
            congrArg (fun z : θ.supp => z.1.1) ht⟩⟩
      · exact ⟨fun h => hne (Subtype.ext h),
          .inr ⟨r.1, congrArg (fun z : θ.supp => z.1.1) hs,
            congrArg (fun z : θ.supp => z.1.1) ht⟩⟩
  have h := MathlibExt.Biology.Dynamics.DeficiencyZero.finrank_span_incidence_eq
    (lcSrc N θ) (lcProd N θ) θ.toSimpleGraph hG
  have hconn := θ.connected_toSimpleGraph
  have h1 : Nat.card θ.toSimpleGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨hconn.preconnected.subsingleton_connectedComponent,
        ⟨θ.toSimpleGraph.connectedComponentMk hconn.nonempty.some⟩⟩
  rw [h1] at h
  exact h

private lemma linkageClassDeficiency_eq_finrank_ker_inf [Finite ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp] :
    N.linkageClassDeficiency θ =
      (finrank ℝ ↥(LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ) : ℤ) := by
  classical
  have hG : ∀ c c' : θ.supp, θ.toSimpleGraph.Adj c c' ↔
      c ≠ c' ∧ ∃ r : {r // N.linkageClassOf r = θ},
        (lcSrc N θ r = c ∧ lcProd N θ r = c') ∨ (lcSrc N θ r = c' ∧ lcProd N θ r = c) := by
    intro c c'
    change N.linkageGraph.Adj c.1 c'.1 ↔ _
    rw [ReactionNetwork.linkageGraph_adj]
    constructor
    · rintro ⟨hne, ⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩⟩
      · exact ⟨fun h => hne (congrArg Subtype.val h),
          ⟨r, ReactionNetwork.linkageClassOf_eq_of_src_mem c.2 hr⟩,
          .inl ⟨Subtype.ext (Subtype.ext hr), Subtype.ext (Subtype.ext hr')⟩⟩
      · exact ⟨fun h => hne (congrArg Subtype.val h),
          ⟨r, ReactionNetwork.linkageClassOf_eq_of_src_mem c'.2 hr⟩,
          .inr ⟨Subtype.ext (Subtype.ext hr), Subtype.ext (Subtype.ext hr')⟩⟩
    · rintro ⟨hne, r, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
      · exact ⟨fun h => hne (Subtype.ext h),
          .inl ⟨r.1, congrArg (fun z : θ.supp => z.1.1) hs,
            congrArg (fun z : θ.supp => z.1.1) ht⟩⟩
      · exact ⟨fun h => hne (Subtype.ext h),
          .inr ⟨r.1, congrArg (fun z : θ.supp => z.1.1) hs,
            congrArg (fun z : θ.supp => z.1.1) ht⟩⟩
  have h := (N.linkageClassNetwork θ).card_sub_card_sub_finrank_eq_finrank_ker_inf
    (fun c : θ.supp => c.1.1) (lcSrc N θ) (lcProd N θ) (fun _ => rfl) (fun _ => rfl)
    θ.toSimpleGraph hG
  have hconn := θ.connected_toSimpleGraph
  have h1 : Nat.card θ.toSimpleGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨hconn.preconnected.subsingleton_connectedComponent,
        ⟨θ.toSimpleGraph.connectedComponentMk hconn.nonempty.some⟩⟩
  rw [h1, ← Nat.card_eq_fintype_card] at h
  exact h

private lemma sum_eq_zero_of_mem_lcDelta
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    {g : θ.supp → ℝ} (hg : g ∈ lcDelta N θ) :
    ∑ c : θ.supp, g c = 0 := by
  classical
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
    simp [Finset.sum_add_distrib, hx, hy]) (fun a x _ hx => by
    simp [← Finset.mul_sum, hx]) hg
  rintro _ ⟨r, rfl⟩
  simp [Finset.sum_sub_distrib]

private lemma sum_mul_inner_eq_zero_of_mem_ker_lcY [Fintype S]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    {g : θ.supp → ℝ} (hg : g ∈ LinearMap.ker (lcY N θ).mulVecLin) (μ : S → ℝ) :
    ∑ c : θ.supp, g c * (∑ s : S, (c.1.1 s : ℝ) * μ s) = 0 := by
  have h0 : ∀ s : S, ∑ c : θ.supp, (c.1.1 s : ℝ) * g c = 0 := fun s => by
    have := congrFun hg s
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, lcY] using this
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have : ∑ c : θ.supp, g c * ((c.1.1 s : ℝ) * μ s) =
      (∑ c : θ.supp, (c.1.1 s : ℝ) * g c) * μ s := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [this, h0 s, zero_mul]

/-! ### Section 2: Laplacian kernel structure under one terminal strong linkage class -/

/-- Any complex reachable by a directed reaction path from a complex in `θ.supp` stays in
`θ.supp`. -/
private lemma mem_supp_of_reaches (N : ReactionNetwork S ρ)
    {θ : N.linkageGraph.ConnectedComponent} {c : θ.supp} {c' : S → ℕ}
    (hpath : Relation.ReflTransGen N.Reacts c.1.1 c') :
    ∃ hmem : c' ∈ N.complexes, (⟨c', hmem⟩ : N.complexes) ∈ θ.supp := by
  induction hpath with
  | refl => exact ⟨c.1.2, c.2⟩
  | tail _ hstep ih =>
    obtain ⟨hmem_b, hb_supp⟩ := ih
    obtain ⟨r, hr1, hr2⟩ := hstep
    refine ⟨hr2 ▸ ReactionNetwork.prod_mem_complexes r, ?_⟩
    have hlc : N.linkageClassOf r = θ :=
      ReactionNetwork.linkageClassOf_eq_of_src_mem hb_supp hr1
    have hprod := N.linkageClassOf_prod r
    rw [hlc] at hprod
    have heq : (⟨N.prod r, ReactionNetwork.prod_mem_complexes r⟩ : N.complexes) =
        ⟨_, hr2 ▸ ReactionNetwork.prod_mem_complexes r⟩ := Subtype.ext hr2
    rw [heq] at hprod
    exact hprod

/-- In a finite linkage class `θ`, every complex `c ∈ θ.supp` reaches some terminal complex in
`θ.supp`. -/
private lemma exists_reaches_terminal [Finite ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) (c : θ.supp) :
    ∃ c' : θ.supp, Relation.ReflTransGen N.Reacts c.1.1 c'.1.1 ∧ IsTerminalComplex N c'.1.1 := by
  classical
  have : Fintype θ.supp := Fintype.ofFinite θ.supp
  let R : Finset θ.supp := univ.filter fun d => Relation.ReflTransGen N.Reacts c.1.1 d.1.1
  have hR_ne : R.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨mem_univ c, Relation.ReflTransGen.refl⟩⟩
  let reachCard : θ.supp → ℕ := fun d =>
    (univ.filter fun e : θ.supp => Relation.ReflTransGen N.Reacts d.1.1 e.1.1).card
  obtain ⟨c', hc'R, hc'min⟩ := Finset.exists_min_image R reachCard hR_ne
  refine ⟨c', (Finset.mem_filter.mp hc'R).2, fun y hy => ?_⟩
  obtain ⟨hymem, hyθ⟩ := mem_supp_of_reaches N hy
  let y' : θ.supp := ⟨⟨y, hymem⟩, hyθ⟩
  have hy'R : y' ∈ R := Finset.mem_filter.mpr
    ⟨mem_univ y', Relation.ReflTransGen.trans (Finset.mem_filter.mp hc'R).2 hy⟩
  have hsub : univ.filter (fun e : θ.supp => Relation.ReflTransGen N.Reacts y'.1.1 e.1.1) ⊆
      univ.filter (fun e : θ.supp => Relation.ReflTransGen N.Reacts c'.1.1 e.1.1) := by
    intro e he
    simp only [Finset.mem_filter, mem_univ, true_and] at he ⊢
    exact Relation.ReflTransGen.trans hy he
  have heq : univ.filter (fun e : θ.supp => Relation.ReflTransGen N.Reacts y'.1.1 e.1.1) =
      univ.filter (fun e : θ.supp => Relation.ReflTransGen N.Reacts c'.1.1 e.1.1) :=
    Finset.eq_of_subset_of_card_le hsub (hc'min y' hy'R)
  have hc'_in : c' ∈ univ.filter (fun e : θ.supp => Relation.ReflTransGen N.Reacts y'.1.1 e.1.1) :=
    heq ▸ Finset.mem_filter.mpr ⟨mem_univ c', Relation.ReflTransGen.refl⟩
  exact (Finset.mem_filter.mp hc'_in).2

/-- If `v` is in the kernel of `lcLaplacian N θ w` (with `w > 0`), then `|v|` is also in the
kernel. -/
private lemma abs_mem_ker_lcLaplacian [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    {w : ρ → ℝ} (hw : ∀ r, 0 < w r) {v : θ.supp → ℝ}
    (hv : lcLaplacian N θ w *ᵥ v = 0) :
    lcLaplacian N θ w *ᵥ (fun c => |v c|) = 0 := by
  classical
  have hbal : ∀ c : θ.supp,
      ∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcProd N θ r = c),
        w r.1 * v (lcSrc N θ r) =
      ∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c),
        w r.1 * v (lcSrc N θ r) := by
    intro c
    have hc := congrFun hv c
    rw [lcLaplacian_mulVec_apply, Pi.zero_apply] at hc
    have hsplit : (∑ r : {r // N.linkageClassOf r = θ},
        w r.1 * v (lcSrc N θ r) *
          ((if lcProd N θ r = c then (1 : ℝ) else 0) -
           (if lcSrc N θ r = c then (1 : ℝ) else 0))) =
      (∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcProd N θ r = c),
        w r.1 * v (lcSrc N θ r)) -
      (∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c),
        w r.1 * v (lcSrc N θ r)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    linarith
  have hle : ∀ c : θ.supp,
      (∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c),
        w r.1 * |v (lcSrc N θ r)|) ≤
      (∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcProd N θ r = c),
        w r.1 * |v (lcSrc N θ r)|) := by
    intro c
    have h1 : ∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c),
        w r.1 * |v (lcSrc N θ r)| =
        |∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c),
          w r.1 * v (lcSrc N θ r)| := by
      have hfactor : ∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c),
          w r.1 * v (lcSrc N θ r) =
          (∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c), w r.1) *
            v c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      have hfactor2 : ∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c),
          w r.1 * |v (lcSrc N θ r)| =
          (∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c), w r.1) *
            |v c| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hfactor, hfactor2, abs_mul,
        abs_of_nonneg (Finset.sum_nonneg fun (r : {r // N.linkageClassOf r = θ}) _ => (hw r.1).le)]
    rw [h1, ← hbal c]
    calc |∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcProd N θ r = c),
            w r.1 * v (lcSrc N θ r)|
        ≤ ∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcProd N θ r = c),
            |w r.1 * v (lcSrc N θ r)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcProd N θ r = c),
            w r.1 * |v (lcSrc N θ r)| :=
          Finset.sum_congr rfl fun r _ => by rw [abs_mul, abs_of_pos (hw r.1)]
  have hsum_eq : ∑ c : θ.supp, (lcLaplacian N θ w *ᵥ fun c => |v c|) c = 0 :=
    sum_lcLaplacian_mulVec_univ N θ w _
  have hnonneg : ∀ c : θ.supp, 0 ≤ (lcLaplacian N θ w *ᵥ fun c => |v c|) c := fun c => by
    rw [lcLaplacian_mulVec_apply]
    have hsplit : (∑ r : {r // N.linkageClassOf r = θ},
        w r.1 * |v (lcSrc N θ r)| *
          ((if lcProd N θ r = c then (1 : ℝ) else 0) -
           (if lcSrc N θ r = c then (1 : ℝ) else 0))) =
      (∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcProd N θ r = c),
        w r.1 * |v (lcSrc N θ r)|) -
      (∑ r ∈ univ.filter (fun r : {r // N.linkageClassOf r = θ} => lcSrc N θ r = c),
        w r.1 * |v (lcSrc N θ r)|) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    linarith [hle c]
  funext c
  exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hnonneg d).mp hsum_eq c (mem_univ c)

/-- Backward propagation of zeros for a nonnegative vector in `ker (lcLaplacian N θ w)`. -/
private lemma lc_src_eq_zero_of_prod_eq_zero [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    {w : ρ → ℝ} (hw : ∀ r, 0 < w r) {v : θ.supp → ℝ} (hv_nn : ∀ c, 0 ≤ v c)
    (hv : lcLaplacian N θ w *ᵥ v = 0) {r : {r // N.linkageClassOf r = θ}}
    (h0 : v (lcProd N θ r) = 0) : v (lcSrc N θ r) = 0 := by
  classical
  have hc := congrFun hv (lcProd N θ r)
  rw [lcLaplacian_mulVec_apply, Pi.zero_apply] at hc
  have hsplit : (∑ r' : {r // N.linkageClassOf r = θ},
      w r'.1 * v (lcSrc N θ r') *
        ((if lcProd N θ r' = lcProd N θ r then (1 : ℝ) else 0) -
         (if lcSrc N θ r' = lcProd N θ r then (1 : ℝ) else 0))) =
    (∑ r' ∈ univ.filter (fun r' : {r // N.linkageClassOf r = θ} => lcProd N θ r' = lcProd N θ r),
      w r'.1 * v (lcSrc N θ r')) -
    (∑ r' ∈ univ.filter (fun r' : {r // N.linkageClassOf r = θ} => lcSrc N θ r' = lcProd N θ r),
      w r'.1 * v (lcSrc N θ r')) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hout : (∑ r' ∈ univ.filter
      (fun r' : {r // N.linkageClassOf r = θ} => lcSrc N θ r' = lcProd N θ r),
      w r'.1 * v (lcSrc N θ r')) = 0 :=
    Finset.sum_eq_zero fun r' hr' => by rw [(Finset.mem_filter.mp hr').2, h0, mul_zero]
  have hin : (∑ r' ∈ univ.filter
      (fun r' : {r // N.linkageClassOf r = θ} => lcProd N θ r' = lcProd N θ r),
      w r'.1 * v (lcSrc N θ r')) = 0 := by linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
    mul_nonneg (hw r'.1).le (hv_nn _)).mp hin r (Finset.mem_filter.mpr ⟨mem_univ r, rfl⟩)
  exact (mul_eq_zero.mp hterm).resolve_left (hw r.1).ne'

/-- Backward propagation along directed paths for a nonnegative kernel vector. -/
private lemma lc_eq_zero_of_reaches [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    {w : ρ → ℝ} (hw : ∀ r, 0 < w r) {v : θ.supp → ℝ} (hv_nn : ∀ c, 0 ≤ v c)
    (hv : lcLaplacian N θ w *ᵥ v = 0) {a b : θ.supp}
    (hpath : Relation.ReflTransGen N.Reacts a.1.1 b.1.1) (hb : v b = 0) : v a = 0 := by
  have haux : ∀ {x y : S → ℕ}, Relation.ReflTransGen N.Reacts x y →
      ∀ (hx : ∃ h, (⟨x, h⟩ : N.complexes) ∈ θ.supp)
        (hy : ∃ h, (⟨y, h⟩ : N.complexes) ∈ θ.supp),
        v ⟨⟨y, hy.1⟩, hy.2⟩ = 0 → v ⟨⟨x, hx.1⟩, hx.2⟩ = 0 := by
    intro x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => intro hx hy h0; exact h0
    | head hstep _ ih =>
      intro hx hy h0
      obtain ⟨r, rfl, rfl⟩ := hstep
      have hlc : N.linkageClassOf r = θ :=
        ReactionNetwork.linkageClassOf_eq_of_src_mem hx.2 rfl
      have hmid_mem : ∃ h, (⟨N.prod r, h⟩ : N.complexes) ∈ θ.supp :=
        ⟨ReactionNetwork.prod_mem_complexes r,
          (N.linkageClassOf_prod r).trans hlc⟩
      have hmid0 : v (lcProd N θ ⟨r, hlc⟩) = 0 := ih hmid_mem hy h0
      exact lc_src_eq_zero_of_prod_eq_zero N θ hw hv_nn hv (r := ⟨r, hlc⟩) hmid0
  exact haux hpath ⟨a.1.2, a.2⟩ ⟨b.1.2, b.2⟩ hb

/-- Every nonnegative vector in `ker (lcLaplacian N θ w)` vanishes outside the terminal strong
linkage class and, if nonzero, is strictly positive on every terminal complex. -/
private lemma nonneg_ker_support_eq_terminal [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (hTθ : (∃ c ∈ θ.supp, IsTerminalComplex N c.1) ∧
      ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp,
        IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
          Relation.ReflTransGen N.Reacts c.1 c'.1)
    {w : ρ → ℝ} (hw : ∀ r, 0 < w r) {v : θ.supp → ℝ} (hv_nn : ∀ c, 0 ≤ v c)
    (hv : lcLaplacian N θ w *ᵥ v = 0) :
    (∀ c : θ.supp, ¬ IsTerminalComplex N c.1.1 → v c = 0) ∧
    (v ≠ 0 → ∀ c : θ.supp, IsTerminalComplex N c.1.1 → 0 < v c) := by
  classical
  let T : Finset θ.supp := univ.filter fun c => IsTerminalComplex N c.1.1
  have hT_closed : ∀ r : {r // N.linkageClassOf r = θ},
      lcSrc N θ r ∈ T → lcProd N θ r ∈ T := by
    intro r hs
    have hst : IsTerminalComplex N (lcSrc N θ r).1.1 := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨mem_univ _, fun y hy => ?_⟩
    have h1 : Relation.ReflTransGen N.Reacts (lcSrc N θ r).1.1 (lcProd N θ r).1.1 :=
      Relation.ReflTransGen.single ⟨r.1, rfl, rfl⟩
    have h2 : Relation.ReflTransGen N.Reacts y (lcSrc N θ r).1.1 :=
      hst y (Relation.ReflTransGen.trans h1 hy)
    exact Relation.ReflTransGen.trans h2 h1
  -- Summing `(L v)_c = 0` over `T` forces every non-terminal complex with an edge into `T` to be 0.
  have hsumT : ∑ c ∈ T, (lcLaplacian N θ w *ᵥ v) c = 0 := by
    simp [hv]
  rw [sum_lcLaplacian_mulVec_subset] at hsumT
  have hterm_nn : ∀ r ∈ (univ : Finset {r // N.linkageClassOf r = θ}),
      0 ≤ w r.1 * v (lcSrc N θ r) *
        ((if lcProd N θ r ∈ T then (1 : ℝ) else 0) -
         (if lcSrc N θ r ∈ T then (1 : ℝ) else 0)) := by
    intro r _
    by_cases hs : lcSrc N θ r ∈ T
    · simp [hs, hT_closed r hs]
    · by_cases hp : lcProd N θ r ∈ T
      · simp only [hs, hp, ↓reduceIte, sub_zero, mul_one]
        exact mul_nonneg (hw r.1).le (hv_nn _)
      · simp [hs, hp]
  have hentry0 : ∀ r : {r // N.linkageClassOf r = θ},
      lcSrc N θ r ∉ T → lcProd N θ r ∈ T → v (lcSrc N θ r) = 0 := by
    intro r hs hp
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsumT r (mem_univ r)
    simp only [hs, hp, ↓reduceIte, sub_zero, mul_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hw r.1).ne'
  -- Every non-terminal complex reaches `T`, so backward propagation gives `v c = 0`.
  have hout : ∀ c : θ.supp, ¬ IsTerminalComplex N c.1.1 → v c = 0 := by
    intro c hc
    obtain ⟨t, hpath, ht⟩ := exists_reaches_terminal N θ c
    have haux : ∀ {x y : S → ℕ}, Relation.ReflTransGen N.Reacts x y →
        ∀ (hx : ∃ h, (⟨x, h⟩ : N.complexes) ∈ θ.supp)
          (hy : ∃ h, (⟨y, h⟩ : N.complexes) ∈ θ.supp),
          ¬ IsTerminalComplex N x → IsTerminalComplex N y →
          v ⟨⟨x, hx.1⟩, hx.2⟩ = 0 := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _ hnt ht; exact absurd ht hnt
      | head hstep _ ih =>
        intro hx hy hnt ht
        obtain ⟨r, rfl, rfl⟩ := hstep
        have hlc : N.linkageClassOf r = θ :=
          ReactionNetwork.linkageClassOf_eq_of_src_mem hx.2 rfl
        have hmid_mem : ∃ h, (⟨N.prod r, h⟩ : N.complexes) ∈ θ.supp :=
          ⟨ReactionNetwork.prod_mem_complexes r,
            (N.linkageClassOf_prod r).trans hlc⟩
        by_cases hmid_t : IsTerminalComplex N (N.prod r)
        · have hs_not : lcSrc N θ ⟨r, hlc⟩ ∉ T := by
            simp only [T, Finset.mem_filter, mem_univ, true_and, lcSrc]
            exact hnt
          have hp_in : lcProd N θ ⟨r, hlc⟩ ∈ T := by
            simp only [T, Finset.mem_filter, mem_univ, true_and, lcProd]
            exact hmid_t
          exact hentry0 ⟨r, hlc⟩ hs_not hp_in
        · have hmid0 : v (lcProd N θ ⟨r, hlc⟩) = 0 := ih hmid_mem hy hmid_t ht
          exact lc_src_eq_zero_of_prod_eq_zero N θ hw hv_nn hv (r := ⟨r, hlc⟩) hmid0
    exact haux hpath ⟨c.1.2, c.2⟩ ⟨t.1.2, t.2⟩ hc ht
  refine ⟨hout, fun hne c hc => ?_⟩
  by_contra hle
  have hc0 : v c = 0 := le_antisymm (not_lt.mp hle) (hv_nn c)
  apply hne
  funext d
  by_cases hd : IsTerminalComplex N d.1.1
  · exact lc_eq_zero_of_reaches N θ hw hv_nn hv (hTθ.2 d.1 d.2 c.1 c.2 hd hc) hc0
  · exact hout d hd

/-- Kernel structure theorem for a linkage class `θ` with one terminal strong linkage class:
every kernel vector has constant sign, there is a canonical nonnegative basis vector `ψ` strictly
positive on the terminal class, and every kernel vector is a scalar multiple of `ψ`. -/
private lemma lcLaplacian_ker_structure [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (hTθ : (∃ c ∈ θ.supp, IsTerminalComplex N c.1) ∧
      ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp,
        IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
          Relation.ReflTransGen N.Reacts c.1 c'.1)
    {w : ρ → ℝ} (hw : ∀ r, 0 < w r) :
    (∀ v : θ.supp → ℝ, lcLaplacian N θ w *ᵥ v = 0 → (∀ c, 0 ≤ v c) ∨ (∀ c, v c ≤ 0)) ∧
    ∃ ψ : θ.supp → ℝ,
      lcLaplacian N θ w *ᵥ ψ = 0 ∧
      (∀ c, 0 ≤ ψ c) ∧
      (∀ c, IsTerminalComplex N c.1.1 → 0 < ψ c) ∧
      (∀ v, lcLaplacian N θ w *ᵥ v = 0 → ∃ γ : ℝ, v = γ • ψ) := by
  classical
  have hsign : ∀ v : θ.supp → ℝ, lcLaplacian N θ w *ᵥ v = 0 →
      (∀ c, 0 ≤ v c) ∨ (∀ c, v c ≤ 0) := by
    intro v hv
    have habs := abs_mem_ker_lcLaplacian N θ hw hv
    let vp : θ.supp → ℝ := fun c => (|v c| + v c) / 2
    let vm : θ.supp → ℝ := fun c => (|v c| - v c) / 2
    have hvp_nn : ∀ c, 0 ≤ vp c := fun c => by
      dsimp only [vp]; linarith [neg_abs_le (v c)]
    have hvm_nn : ∀ c, 0 ≤ vm c := fun c => by
      dsimp only [vm]; linarith [le_abs_self (v c)]
    have hvp_ker : lcLaplacian N θ w *ᵥ vp = 0 := by
      have : vp = (1 / 2 : ℝ) • ((fun c => |v c|) + v) := by
        funext c; simp [vp, div_eq_inv_mul]
      rw [this, Matrix.mulVec_smul, Matrix.mulVec_add, habs, hv, add_zero, smul_zero]
    have hvm_ker : lcLaplacian N θ w *ᵥ vm = 0 := by
      have : vm = (1 / 2 : ℝ) • ((fun c => |v c|) - v) := by
        funext c; simp [vm, div_eq_inv_mul]
      rw [this, Matrix.mulVec_smul, Matrix.mulVec_sub, habs, hv, sub_zero, smul_zero]
    by_cases hvp0 : vp = 0
    · right; intro c
      have := congrFun hvp0 c
      dsimp only [vp, Pi.zero_apply] at this
      linarith [le_abs_self (v c)]
    · by_cases hvm0 : vm = 0
      · left; intro c
        have := congrFun hvm0 c
        dsimp only [vm, Pi.zero_apply] at this
        linarith [neg_abs_le (v c)]
      · exfalso
        obtain ⟨c₀, hc₀θ, hc₀t⟩ := hTθ.1
        have hp := (nonneg_ker_support_eq_terminal N θ hTθ hw hvp_nn hvp_ker).2 hvp0
          ⟨c₀, hc₀θ⟩ hc₀t
        have hm := (nonneg_ker_support_eq_terminal N θ hTθ hw hvm_nn hvm_ker).2 hvm0
          ⟨c₀, hc₀θ⟩ hc₀t
        dsimp only [vp, vm] at hp hm
        rcases le_total 0 (v ⟨c₀, hc₀θ⟩) with h | h
        · rw [abs_of_nonneg h] at hm; linarith
        · rw [abs_of_nonpos h] at hp; linarith
  -- Construct a nonzero kernel vector from `det (lcLaplacian) = 0`.
  have hdet : (lcLaplacian N θ w).det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨1, ?_, ?_⟩
    · intro h1
      obtain ⟨c₀, hc₀θ, _⟩ := hTθ.1
      have := congrFun h1 ⟨c₀, hc₀θ⟩
      simp at this
    · funext b
      simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply]
      have hcol := sum_lcLaplacian_mulVec_univ N θ w (Pi.single b 1)
      have hsingle : ∀ a : θ.supp, (lcLaplacian N θ w *ᵥ Pi.single b 1) a =
          lcLaplacian N θ w a b := fun a => by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simpa [hsingle] using hcol
  obtain ⟨ψ₀, hψ₀_ne, hψ₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let ψ : θ.supp → ℝ := fun c => |ψ₀ c|
  have hψ_ker : lcLaplacian N θ w *ᵥ ψ = 0 := abs_mem_ker_lcLaplacian N θ hw hψ₀_ker
  have hψ_nn : ∀ c, 0 ≤ ψ c := fun c => abs_nonneg _
  have hψ_ne : ψ ≠ 0 := fun h => hψ₀_ne (funext fun c => abs_eq_zero.mp (congrFun h c))
  have hψ_pos : ∀ c : θ.supp, IsTerminalComplex N c.1.1 → 0 < ψ c :=
    (nonneg_ker_support_eq_terminal N θ hTθ hw hψ_nn hψ_ker).2 hψ_ne
  refine ⟨hsign, ψ, hψ_ker, hψ_nn, hψ_pos, fun v hv => ?_⟩
  obtain ⟨c₀, hc₀θ, hc₀t⟩ := hTθ.1
  let t₀ : θ.supp := ⟨c₀, hc₀θ⟩
  have hψt₀ : 0 < ψ t₀ := hψ_pos t₀ hc₀t
  let γ : ℝ := v t₀ / ψ t₀
  refine ⟨γ, ?_⟩
  let d : θ.supp → ℝ := v - γ • ψ
  have hd_ker : lcLaplacian N θ w *ᵥ d = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hψ_ker, smul_zero, sub_zero]
  have hd_t₀ : d t₀ = 0 := by
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, γ]
    field_simp [hψt₀.ne']
    ring
  have hd_zero : d = 0 := by
    rcases hsign d hd_ker with hnn | hnp
    · by_contra hne
      have := (nonneg_ker_support_eq_terminal N θ hTθ hw hnn hd_ker).2 hne t₀ hc₀t
      linarith
    · have hnn : ∀ c, 0 ≤ (-d) c := fun c => neg_nonneg.mpr (hnp c)
      have hneg_ker : lcLaplacian N θ w *ᵥ (-d) = 0 := by
        rw [Matrix.mulVec_neg, hd_ker, neg_zero]
      by_contra hne
      have hne' : -d ≠ 0 := fun h => hne (neg_eq_zero.mp h)
      have := (nonneg_ker_support_eq_terminal N θ hTθ hw hnn hneg_ker).2 hne' t₀ hc₀t
      simp only [Pi.neg_apply, hd_t₀, neg_zero] at this
      linarith
  exact sub_eq_zero.mp hd_zero

private lemma lcLaplacian_range_eq_lcDelta [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (hTθ : (∃ c ∈ θ.supp, IsTerminalComplex N c.1) ∧
      ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp,
        IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
          Relation.ReflTransGen N.Reacts c.1 c'.1)
    {w : ρ → ℝ} (hw : ∀ r, 0 < w r) :
    LinearMap.range (lcLaplacian N θ w).mulVecLin = lcDelta N θ := by
  have hle : LinearMap.range (lcLaplacian N θ w).mulVecLin ≤ lcDelta N θ := by
    rintro _ ⟨v, rfl⟩
    exact lcLaplacian_mulVec_mem_lcDelta N θ w v
  obtain ⟨_, ψ, hψ_ker, _, hψ_pos, hψ_span⟩ := lcLaplacian_ker_structure N θ hTθ hw
  have hψ_ne : ψ ≠ 0 := by
    obtain ⟨c₀, hc₀θ, hc₀t⟩ := hTθ.1
    intro h; have := congrFun h ⟨c₀, hc₀θ⟩
    simp only [Pi.zero_apply] at this
    linarith [hψ_pos ⟨c₀, hc₀θ⟩ hc₀t]
  have hker_eq : LinearMap.ker (lcLaplacian N θ w).mulVecLin = Submodule.span ℝ {ψ} := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    exact ⟨fun hv => let ⟨γ, hγ⟩ := hψ_span v hv; ⟨γ, hγ.symm⟩,
      fun ⟨γ, hγ⟩ => by rw [← hγ, Matrix.mulVec_smul, hψ_ker, smul_zero]⟩
  have hker_dim : finrank ℝ (LinearMap.ker (lcLaplacian N θ w).mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hψ_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (lcLaplacian N θ w).mulVecLin
  rw [hker_dim, Module.finrank_fintype_fun_eq_card] at hrn
  have hdim_eq : finrank ℝ (LinearMap.range (lcLaplacian N θ w).mulVecLin) =
      finrank ℝ (lcDelta N θ) := by
    rw [finrank_lcDelta N θ]
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq

/-! ### Section 3: Single-linkage-class log-orthogonality (Uniqueness core) -/

/-- On a linkage class `θ` with one terminal strong linkage class and `δ_θ ≤ 1`, any two positive
equilibria `x` and `y` of `θ` satisfy `log(x/y) ⊥ 𝒮_θ`. -/
private lemma log_orthogonal_on_linkageClass [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent)
    (hTθ : (∃ c ∈ θ.supp, IsTerminalComplex N c.1) ∧
      ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp,
        IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
          Relation.ReflTransGen N.Reacts c.1 c'.1)
    (hδθ : N.linkageClassDeficiency θ ≤ 1)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {x y : S → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxe : N.linkageClassField θ k x = 0) (hye : N.linkageClassField θ k y = 0) :
    ∀ r : ρ, N.linkageClassOf r = θ →
      (fun s => Real.log (x s) - Real.log (y s)) ⬝ᵥ
        (fun s => (N.prod r s : ℝ) - N.src r s) = 0 := by
  classical
  have : Fintype θ.supp := Fintype.ofFinite θ.supp
  let μ : S → ℝ := fun s => Real.log (x s) - Real.log (y s)
  let a : θ.supp → ℝ := fun c => ∑ s : S, (c.1.1 s : ℝ) * μ s
  let u : θ.supp → ℝ := fun c => Real.exp (a c)
  have hu_eq : ∀ c : θ.supp, u c * (∏ s, y s ^ c.1.1 s) = ∏ s, x s ^ c.1.1 s := fun c => by
    simp only [u, a, μ, Real.exp_sum]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hx s), Real.exp_log (hy s), div_pow]
    have hys : y s ^ c.1.1 s ≠ 0 := (pow_pos (hy s) _).ne'
    field_simp [hys]
  -- Reweighted Laplacian `L_y` with positive weights `k' r = k r * y^(src r)`.
  let k' : ρ → ℝ := fun r => k r * ∏ s, y s ^ N.src r s
  have hk' : ∀ r, 0 < k' r := fun r => mul_pos (hk r) (Finset.prod_pos fun s _ => pow_pos (hy s) _)
  let L : Matrix θ.supp θ.supp ℝ := lcLaplacian N θ k'
  have hLu_mem : L *ᵥ u ∈ LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ := by
    refine ⟨?_, lcLaplacian_mulVec_mem_lcDelta N θ k' u⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hre : L *ᵥ u = lcLaplacian N θ k *ᵥ (fun c => ∏ s, x s ^ c.1.1 s) := by
      rw [lcLaplacian_reweight]; congr 1; funext c; exact hu_eq c
    rw [hre, lcY_mulVec_lcLaplacian_eq_linkageClassField, hxe]
  have hL1_mem : L *ᵥ (1 : θ.supp → ℝ) ∈ LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ := by
    refine ⟨?_, lcLaplacian_mulVec_mem_lcDelta N θ k' 1⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hre : L *ᵥ (1 : θ.supp → ℝ) = lcLaplacian N θ k *ᵥ (fun c => ∏ s, y s ^ c.1.1 s) := by
      rw [lcLaplacian_reweight]; congr 1; funext c; simp
    rw [hre, lcY_mulVec_lcLaplacian_eq_linkageClassField, hye]
  -- Since `dim (ker Y_θ ⊓ Δ_θ) ≤ 1`, both `L *ᵥ u` and `L *ᵥ 1` are multiples of a single `g`.
  have hdim_le : finrank ℝ ↥(LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ) ≤ 1 := by
    have h := linkageClassDeficiency_eq_finrank_ker_inf N θ
    omega
  have hex_g : ∃ g : θ.supp → ℝ, g ∈ LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ ∧
      ∃ α β : ℝ, L *ᵥ u = α • g ∧ L *ᵥ (1 : θ.supp → ℝ) = β • g := by
    by_cases hbot : (LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ) = ⊥
    · refine ⟨0, Submodule.zero_mem _, 0, 0, ?_, ?_⟩
      · rw [zero_smul]; exact (Submodule.mem_bot ℝ).mp (hbot ▸ hLu_mem)
      · rw [zero_smul]; exact (Submodule.mem_bot ℝ).mp (hbot ▸ hL1_mem)
    · have hne_bot : ∃ g ∈ LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ, g ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot (eq_bot_iff.mpr fun z hz => (Submodule.mem_bot ℝ).mpr (hall z hz))
      obtain ⟨g, hg_mem, hg_ne⟩ := hne_bot
      have hspan : Submodule.span ℝ {g} = LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem)) ?_
        rw [finrank_span_singleton hg_ne]
        have hpos : 0 < finrank ℝ ↥(LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ) :=
          Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨g, hg_mem⟩, by simpa using hg_ne⟩
        omega
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hLu_mem)
      obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hL1_mem)
      exact ⟨g, hg_mem, α, β, hα.symm, hβ.symm⟩
  obtain ⟨g, hg_mem, α, β, hLu, hL1⟩ := hex_g
  -- Main claim: `a` is constant on `θ.supp`.
  have ha_const : ∀ c₁ c₂ : θ.supp, a c₁ = a c₂ := by
    by_contra hnc
    push Not at hnc
    let vals : Finset ℝ := univ.image a
    have hvals_ne : vals.Nonempty := ⟨a hnc.choose, Finset.mem_image_of_mem a (mem_univ _)⟩
    let Lvals : List ℝ := vals.sort (· ≤ ·)
    have hLvals_len : 2 ≤ Lvals.length := by
      obtain ⟨c₁, c₂, hne⟩ := hnc
      have h1 : a c₁ ∈ vals := Finset.mem_image_of_mem a (mem_univ _)
      have h2 : a c₂ ∈ vals := Finset.mem_image_of_mem a (mem_univ _)
      have hcard : 2 ≤ vals.card := Finset.one_lt_card.mpr ⟨a c₁, h1, a c₂, h2, hne⟩
      simpa [Lvals] using hcard
    have hLvals_sorted : Lvals.Pairwise (· < ·) :=
      ((Finset.pairwise_sort vals (· ≤ ·)).and
        (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup vals (· ≤ ·)))).imp
        fun h => lt_of_le_of_ne h.1 h.2
    have hLvals_lt : ∀ i j : Fin Lvals.length, i < j → Lvals[i] < Lvals[j] := fun i j hij =>
      List.pairwise_iff_getElem.mp hLvals_sorted i.val j.val i.isLt j.isLt hij
    let m : ℕ := Lvals.length
    have hm2 : 2 ≤ m := hLvals_len
    let t_min : ℝ := Real.exp (Lvals[0]'(by omega))
    let t_max : ℝ := Real.exp (Lvals[m - 1]'(by omega))
    have ht_lt : t_min < t_max :=
      Real.exp_lt_exp.mpr (hLvals_lt ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by simp [Fin.lt_def]; omega))
    have hker_struct := lcLaplacian_ker_structure N θ hTθ hk'
    -- Case 1: `α = 0 ∧ β = 0` contradicts `dim ker L = 1`.
    by_cases hαβ : α = 0 ∧ β = 0
    · obtain ⟨_, ψ, _, _, _, hspan⟩ := hker_struct
      have hLu0 : L *ᵥ u = 0 := by rw [hLu, hαβ.1, zero_smul]
      have hL10 : L *ᵥ (1 : θ.supp → ℝ) = 0 := by rw [hL1, hαβ.2, zero_smul]
      obtain ⟨γ₁, hγ₁⟩ := hspan u hLu0
      obtain ⟨γ₂, hγ₂⟩ := hspan 1 hL10
      have hγ₂_ne : γ₂ ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hγ₂
        obtain ⟨c₀, hc₀θ, _⟩ := hTθ.1
        have := congrFun hγ₂ ⟨c₀, hc₀θ⟩; simp at this
      have hu_const : ∀ c₁ c₂ : θ.supp, u c₁ = u c₂ := fun c₁ c₂ => by
        have h1 : ∀ c, u c = γ₁ / γ₂ := fun c => by
          have h1c := congrFun hγ₁ c
          have h2c := congrFun hγ₂ c
          simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul] at h1c h2c
          have hψc : ψ c = 1 / γ₂ := by rw [eq_div_iff hγ₂_ne]; linarith
          rw [h1c, hψc]; ring
        rw [h1 c₁, h1 c₂]
      obtain ⟨c₁, c₂, hne⟩ := hnc
      exact hne (Real.exp_injective (hu_const c₁ c₂))
    -- Case 2: `∃ t* ∈ (t_min, t_max), α - t* * β = 0` contradicts constant sign of `ker L`.
    · by_cases hroot : ∃ t : ℝ, t_min < t ∧ t < t_max ∧ α - t * β = 0
      · obtain ⟨t, ht1, ht2, hφ0⟩ := hroot
        have hker : L *ᵥ (u - t • (1 : θ.supp → ℝ)) = 0 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hLu, hL1, smul_smul, ← sub_smul, hφ0,
            zero_smul]
        have hmin_mem : Lvals[0]'(by omega) ∈ vals :=
          (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
        have hmax_mem : Lvals[m - 1]'(by omega) ∈ vals :=
          (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
        obtain ⟨c_min, _, hc_min⟩ := Finset.mem_image.mp hmin_mem
        obtain ⟨c_max, _, hc_max⟩ := Finset.mem_image.mp hmax_mem
        have hneg : (u - t • (1 : θ.supp → ℝ)) c_min < 0 := by
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, u, hc_min]
          linarith
        have hpos : 0 < (u - t • (1 : θ.supp → ℝ)) c_max := by
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, u, hc_max]
          linarith
        rcases hker_struct.1 _ hker with hnn | hnp
        · linarith [hnn c_min]
        · linarith [hnp c_max]
      -- Case 3: `φ(t) = α - t * β` has strict constant sign on `(t_min, t_max)`.
      · push Not at hroot
        have hφ_ne : ∀ t, t_min < t → t < t_max → α - t * β ≠ 0 := hroot
        have hφ_sign : (∀ t, t_min < t → t < t_max → 0 < α - t * β) ∨
            (∀ t, t_min < t → t < t_max → α - t * β < 0) := by
          let t_mid := (t_min + t_max) / 2
          have hm1 : t_min < t_mid := by dsimp only [t_mid]; linarith
          have hm2' : t_mid < t_max := by dsimp only [t_mid]; linarith
          rcases lt_or_gt_of_ne (hφ_ne t_mid hm1 hm2') with hlt | hgt
          · right; intro t ht1 ht2
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hpos
            · exact hφ_ne t ht1 ht2 heq.symm
            · have hβ_ne : β ≠ 0 := by intro hβ; rw [hβ, mul_zero, sub_zero] at hlt hpos; linarith
              let t₀ := α / β
              have hφt₀ : α - t₀ * β = 0 := by dsimp only [t₀]; field_simp [hβ_ne]; ring
              have hprod_neg : (t₀ - t_mid) * (t₀ - t) < 0 := by
                have h1 : (t₀ - t_mid) * (t₀ - t) =
                    ((α - t_mid * β) * (α - t * β)) / β ^ 2 := by
                  dsimp only [t₀]; field_simp [hβ_ne]
                rw [h1]
                exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlt hpos)
                  (sq_pos_of_ne_zero hβ_ne)
              exact hφ_ne t₀ (by nlinarith) (by nlinarith) hφt₀
          · left; intro t ht1 ht2
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with heq | hneg
            · exact hφ_ne t ht1 ht2 heq
            · have hβ_ne : β ≠ 0 := by intro hβ; rw [hβ, mul_zero, sub_zero] at hgt hneg; linarith
              let t₀ := α / β
              have hφt₀ : α - t₀ * β = 0 := by dsimp only [t₀]; field_simp [hβ_ne]; ring
              have hprod_neg : (t₀ - t_mid) * (t₀ - t) < 0 := by
                have h1 : (t₀ - t_mid) * (t₀ - t) =
                    ((α - t_mid * β) * (α - t * β)) / β ^ 2 := by
                  dsimp only [t₀]; field_simp [hβ_ne]
                rw [h1]
                exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hgt hneg)
                  (sq_pos_of_ne_zero hβ_ne)
              exact hφ_ne t₀ (by nlinarith) (by nlinarith) hφt₀
        -- Telescoping upper-level decomposition of `a c`.
        let U : Fin (m - 1) → Finset θ.supp := fun j =>
          univ.filter fun c => Lvals[j.val + 1]'(by omega) ≤ a c
        have ha_decomp : ∀ c : θ.supp,
            a c = Lvals[0]'(by omega) +
              ∑ j : Fin (m - 1),
                (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) *
                  (if c ∈ U j then (1 : ℝ) else 0) := by
          intro c
          have hmem : a c ∈ Lvals :=
            (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_image_of_mem a (mem_univ c))
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
          have hterm : ∀ j : Fin (m - 1),
              (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) *
                (if c ∈ U j then (1 : ℝ) else 0) =
              if j.val < idx then
                Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega) else 0 := by
            intro j
            have hiff : c ∈ U j ↔ j.val < idx := by
              simp only [U, Finset.mem_filter, mem_univ, true_and, ← hidx_eq]
              constructor
              · intro hle
                by_contra hge; push Not at hge
                exact not_lt.mpr hle (hLvals_lt ⟨idx, hidx_lt⟩ ⟨j.val + 1, by omega⟩
                  (by simp [Fin.lt_def]; omega))
              · intro hlt
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
                · subst heq; exact le_rfl
                · exact (hLvals_lt ⟨j.val + 1, by omega⟩ ⟨idx, hidx_lt⟩
                    (by simp only [Fin.mk_lt_mk]; exact hlt')).le
            by_cases hjk : j.val < idx
            · rw [ite_eq_left (hiff.mpr hjk), mul_one, ite_eq_left hjk]
            · rw [ite_eq_right (mt hiff.mp hjk), mul_zero, ite_eq_right hjk]
          simp_rw [hterm]
          rw [← Finset.sum_filter]
          have htele : ∀ r : ℕ, (hr : r < m) →
              Lvals[0]'(by omega) +
                ∑ j ∈ (univ : Finset (Fin (m - 1))).filter (fun j => j.val < r),
                  (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) = Lvals[r]'hr := by
            intro r
            induction r with
            | zero => intro _; simp
            | succ r ih =>
              intro hr
              let jr : Fin (m - 1) := ⟨r, by omega⟩
              have hfilt : (univ : Finset (Fin (m - 1))).filter (fun j => j.val < r + 1) =
                  insert jr ((univ : Finset (Fin (m - 1))).filter (fun j => j.val < r)) := by
                ext j; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, jr]
                omega
              have hnot : jr ∉ (univ : Finset (Fin (m - 1))).filter (fun j => j.val < r) := by
                simp [jr]
              rw [hfilt, Finset.sum_insert hnot]
              have hprev := ih (by omega)
              dsimp only [jr]
              linarith
          rw [htele idx hidx_lt, hidx_eq]
        -- Combine with `∑ c, g c = 0` and `∑ c, g c * a c = 0`.
        have hsum_g : ∑ c : θ.supp, g c = 0 := sum_eq_zero_of_mem_lcDelta N θ hg_mem.2
        have hsum_ga : ∑ c : θ.supp, g c * a c = 0 :=
          sum_mul_inner_eq_zero_of_mem_ker_lcY N θ hg_mem.1 μ
        have hzero_tele : ∑ j : Fin (m - 1),
            (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) *
              (∑ c ∈ U j, g c) = 0 := by
          have h1 : ∑ c : θ.supp, g c * a c =
              Lvals[0]'(by omega) * (∑ c : θ.supp, g c) +
              ∑ j : Fin (m - 1),
                (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) *
                  (∑ c ∈ U j, g c) := by
            simp_rw [ha_decomp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun c _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hrew : ∑ i ∈ U j, (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) * g i =
                  ∑ c : θ.supp, if c ∈ U j then
                    (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) * g c else 0 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [hrew]
              refine Finset.sum_congr rfl fun c _ => by
                by_cases hc : c ∈ U j
                · simp [hc]; ring
                · simp [hc]
          rw [hsum_ga, hsum_g, mul_zero, zero_add] at h1
          exact h1.symm
        -- For every `j`, `U j` is nonempty and proper, and `φ(t_j) * ∑_{c ∈ U j} g c < 0`.
        have hcut : ∀ j : Fin (m - 1),
            let tj := (Real.exp (Lvals[j.val]'(by omega)) +
                       Real.exp (Lvals[j.val + 1]'(by omega))) / 2
            t_min < tj ∧ tj < t_max ∧ (α - tj * β) * (∑ c ∈ U j, g c) < 0 := by
          intro j
          dsimp only
          let tj := (Real.exp (Lvals[j.val]'(by omega)) +
                     Real.exp (Lvals[j.val + 1]'(by omega))) / 2
          have hlt_j : Real.exp (Lvals[j.val]'(by omega)) <
              Real.exp (Lvals[j.val + 1]'(by omega)) :=
            Real.exp_lt_exp.mpr (hLvals_lt ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
              (by simp [Fin.lt_def]))
          have hle_min : t_min ≤ Real.exp (Lvals[j.val]'(by omega)) := by
            by_cases hj0 : j.val = 0
            · simp [t_min, hj0]
            · exact (Real.exp_lt_exp.mpr (hLvals_lt ⟨0, by omega⟩ ⟨j.val, by omega⟩
                (by simp [Fin.lt_def]; omega))).le
          have hle_max : Real.exp (Lvals[j.val + 1]'(by omega)) ≤ t_max := by
            by_cases hjm : j.val + 1 = m - 1
            · simp [t_max, hjm]
            · exact (Real.exp_lt_exp.mpr (hLvals_lt ⟨j.val + 1, by omega⟩ ⟨m - 1, by omega⟩
                (by simp [Fin.lt_def]; omega))).le
          have hU_ne : (U j).Nonempty := by
            have hmem : Lvals[j.val + 1]'(by omega) ∈ vals :=
              (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
            obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
            exact ⟨c, Finset.mem_filter.mpr ⟨mem_univ c, hc.ge⟩⟩
          have hU_proper : U j ≠ univ := by
            intro huniv
            have hmem : Lvals[j.val]'(by omega) ∈ vals :=
              (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
            obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
            have hcU : c ∈ U j := huniv ▸ mem_univ c
            have hle := (Finset.mem_filter.mp hcU).2
            rw [hc] at hle
            exact not_lt.mpr hle (hLvals_lt ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
              (by simp [Fin.lt_def]))
          have hpos_U : ∀ c ∈ U j, 0 < (u - tj • (1 : θ.supp → ℝ)) c := fun c hc => by
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, u]
            have hle := (Finset.mem_filter.mp hc).2
            have hexp : Real.exp (Lvals[j.val + 1]'(by omega)) ≤ Real.exp (a c) :=
              Real.exp_le_exp.mpr hle
            dsimp only [tj]; linarith
          have hneg_Uc : ∀ c, c ∉ U j → (u - tj • (1 : θ.supp → ℝ)) c < 0 := fun c hc => by
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, u]
            have hlt_a : a c < Lvals[j.val + 1]'(by omega) := by
              simp only [U, Finset.mem_filter, mem_univ, true_and, not_le] at hc
              exact hc
            have hmem : a c ∈ Lvals :=
              (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_image_of_mem a (mem_univ c))
            obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
            have hkj : k ≤ j.val := by
              by_contra hgt; push Not at hgt
              have hle : Lvals[j.val + 1]'(by omega) ≤ Lvals[k]'hk_lt := by
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
                · subst heq; exact le_rfl
                · exact (hLvals_lt ⟨j.val + 1, by omega⟩ ⟨k, hk_lt⟩
                    (by simp only [Fin.mk_lt_mk]; exact hlt')).le
              linarith
            have ha_le : a c ≤ Lvals[j.val]'(by omega) := by
              rw [← hk_eq]
              rcases eq_or_lt_of_le hkj with rfl | hlt'
              · exact le_rfl
              · exact (hLvals_lt ⟨k, hk_lt⟩ ⟨j.val, by omega⟩
                  (by simp only [Fin.mk_lt_mk]; exact hlt')).le
            have hexp : Real.exp (a c) ≤ Real.exp (Lvals[j.val]'(by omega)) :=
              Real.exp_le_exp.mpr ha_le
            dsimp only [tj]; linarith
          have hstrict := sum_lcLaplacian_mulVec_strict_neg N θ hk' hU_ne hU_proper hpos_U hneg_Uc
          have hval : ∑ c ∈ U j, (L *ᵥ (u - tj • (1 : θ.supp → ℝ))) c =
              (α - tj * β) * (∑ c ∈ U j, g c) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hLu, hL1, smul_smul, ← sub_smul]
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [hval] at hstrict
          exact ⟨by linarith, by linarith, hstrict⟩
        -- Every term in `hzero_tele` has the same strict sign, contradicting `= 0`.
        let j₀ : Fin (m - 1) := ⟨0, by omega⟩
        rcases hφ_sign with hpos_φ | hneg_φ
        · have hneg_term : ∀ j : Fin (m - 1),
              (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) *
                (∑ c ∈ U j, g c) < 0 := fun j => by
            obtain ⟨ht1, ht2, hprod⟩ := hcut j
            have hφp := hpos_φ _ ht1 ht2
            have hS_neg : ∑ c ∈ U j, g c < 0 := by nlinarith
            have hdiff : 0 < Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega) :=
              sub_pos.mpr (hLvals_lt ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
                (by simp [Fin.lt_def]))
            exact mul_neg_of_pos_of_neg hdiff hS_neg
          have hlt0 : ∑ j : Fin (m - 1),
              (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) *
                (∑ c ∈ U j, g c) < 0 :=
            neg_pos.mp (by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_pos' (fun j _ => neg_nonneg.mpr (hneg_term j).le)
                ⟨j₀, mem_univ j₀, neg_pos.mpr (hneg_term j₀)⟩)
          linarith
        · have hpos_term : ∀ j : Fin (m - 1),
              0 < (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) *
                (∑ c ∈ U j, g c) := fun j => by
            obtain ⟨ht1, ht2, hprod⟩ := hcut j
            have hφn := hneg_φ _ ht1 ht2
            have hS_pos : 0 < ∑ c ∈ U j, g c := by nlinarith
            have hdiff : 0 < Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega) :=
              sub_pos.mpr (hLvals_lt ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
                (by simp [Fin.lt_def]))
            exact mul_pos hdiff hS_pos
          have hgt0 : 0 < ∑ j : Fin (m - 1),
              (Lvals[j.val + 1]'(by omega) - Lvals[j.val]'(by omega)) *
                (∑ c ∈ U j, g c) :=
            Finset.sum_pos (fun j _ => hpos_term j) ⟨j₀, mem_univ j₀⟩
          linarith
  -- Conclude `μ ⬝ᵥ (prod r - src r) = 0` for every reaction `r` of `θ`.
  intro r hr
  have h := ha_const (lcProd N θ ⟨r, hr⟩) (lcSrc N θ ⟨r, hr⟩)
  simp only [a, lcProd, lcSrc] at h
  simp only [dotProduct]
  calc ∑ s : S, (Real.log (x s) - Real.log (y s)) * ((N.prod r s : ℝ) - N.src r s)
      = (∑ s : S, (N.prod r s : ℝ) * μ s) - (∑ s : S, (N.src r s : ℝ) * μ s) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by simp only [μ]; ring
    _ = 0 := sub_eq_zero.mpr h

/-! ### Section 4: Single-linkage-class existence in the weakly reversible case (1D IVT) -/

/-- Under weak reversibility, every complex in a linkage class is terminal. -/
private lemma isTerminalComplex_of_isWeaklyReversible (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) (c : S → ℕ) : IsTerminalComplex N c := by
  intro c' hpath
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨r, rfl, rfl⟩ := hstep
    exact Relation.ReflTransGen.trans (hwr r) ih

/-- Under weak reversibility, any two complexes in the same linkage class reach each other. -/
private lemma reaches_of_mem_supp_of_isWeaklyReversible (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {θ : N.linkageGraph.ConnectedComponent}
    {a b : θ.supp} : Relation.ReflTransGen N.Reacts a.1.1 b.1.1 := by
  obtain ⟨p⟩ := θ.connected_toSimpleGraph.preconnected a b
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons u v _ hadj _ ih =>
    have huv : Relation.ReflTransGen N.Reacts u.1.1 v.1.1 := by
      change N.linkageGraph.Adj u.1 v.1 at hadj
      rw [ReactionNetwork.linkageGraph_adj] at hadj
      rcases hadj with ⟨_, ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩⟩
      · exact Relation.ReflTransGen.single ⟨r, hr1, hr2⟩
      · rw [← hr2, ← hr1]; exact hwr r
    exact Relation.ReflTransGen.trans huv ih

/-- Solvability of the log-linear system `⟨prod r - src r, η⟩ = φ (prod r) - φ (src r)` on a
linkage class `θ` whenever `φ` is orthogonal to `ker Y_θ ∩ Δ_θ`. -/
private lemma exists_log_solution_on_linkageClass [Fintype S] [Finite ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent) [Fintype θ.supp]
    (φ : θ.supp → ℝ)
    (horth : ∀ g ∈ LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ,
      ∑ c : θ.supp, g c * φ c = 0) :
    ∃ η : S → ℝ, ∀ r : {r // N.linkageClassOf r = θ},
      ∑ s : S, ((N.prod r.1 s : ℝ) - N.src r.1 s) * η s =
        φ (lcProd N θ r) - φ (lcSrc N θ r) := by
  classical
  have : Fintype ρ := Fintype.ofFinite ρ
  let v : {r // N.linkageClassOf r = θ} → S → ℝ :=
    fun r s => (N.prod r.1 s : ℝ) - N.src r.1 s
  let f : ({r // N.linkageClassOf r = θ} → ℝ) →ₗ[ℝ] (S → ℝ) := Fintype.linearCombination ℝ v
  let β : Module.Dual ℝ ({r // N.linkageClassOf r = θ} → ℝ) :=
    Fintype.linearCombination ℝ fun r => φ (lcProd N θ r) - φ (lcSrc N θ r)
  have hβ : β ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro α hα
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hα
    let g : θ.supp → ℝ :=
      ∑ r : {r // N.linkageClassOf r = θ},
        α r • (Pi.single (lcProd N θ r) (1 : ℝ) - Pi.single (lcSrc N θ r) 1 : θ.supp → ℝ)
    have hg_delta : g ∈ lcDelta N θ :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (by
        unfold lcDelta
        refine Submodule.subset_span ⟨r, ?_⟩
        funext c
        by_cases h1 : c = lcProd N θ r <;> by_cases h2 : c = lcSrc N θ r <;>
          simp [Pi.single_apply, h1, h2])
    have hg_ker : g ∈ LinearMap.ker (lcY N θ).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext s
      simp only [Matrix.mulVec, dotProduct, lcY, Matrix.of_apply, g, Finset.sum_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply]
      have hre : ∑ c : θ.supp, (c.1.1 s : ℝ) *
          ∑ r : {r // N.linkageClassOf r = θ},
            α r * ((if c = lcProd N θ r then (1 : ℝ) else 0) -
                   (if c = lcSrc N θ r then (1 : ℝ) else 0)) =
          ∑ r : {r // N.linkageClassOf r = θ}, α r * v r s := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : ∀ c : θ.supp,
            (c.1.1 s : ℝ) * (α r * ((if c = lcProd N θ r then (1 : ℝ) else 0) -
              (if c = lcSrc N θ r then (1 : ℝ) else 0))) =
            α r * ((if c = lcProd N θ r then (c.1.1 s : ℝ) else 0) -
                   (if c = lcSrc N θ r then (c.1.1 s : ℝ) else 0)) := fun c => by
          split_ifs <;> ring
        simp_rw [h1]
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ,
          ↓reduceIte]
        rfl
      rw [hre]
      have hs := congrFun hα s
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hs
    have h0 := horth g ⟨hg_ker, hg_delta⟩
    have hrew : ∑ c : θ.supp, g c * φ c = β α := by
      simp only [g, β, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Pi.single_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : ∀ c : θ.supp,
          α r * ((if c = lcProd N θ r then (1 : ℝ) else 0) -
                 (if c = lcSrc N θ r then (1 : ℝ) else 0)) * φ c =
          α r * ((if c = lcProd N θ r then φ c else 0) -
                 (if c = lcSrc N θ r then φ c else 0)) := fun c => by
        split_ifs <;> ring
      simp_rw [h1]
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ,
        ↓reduceIte]
    rw [← hrew, h0]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hβ
  obtain ⟨ψ, hψ⟩ := hβ
  refine ⟨fun s => ψ (Pi.single s 1), fun r => ?_⟩
  have h := LinearMap.congr_fun hψ (Pi.single r 1)
  simp only [LinearMap.dualMap_apply, f, β, Fintype.linearCombination_apply_single, one_smul] at h
  rw [← h, pi_eq_sum_univ (v r), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul]
  change v r s * ψ (Pi.single s 1) = _
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- For a weakly reversible network, on any linkage class `θ` with `δ_θ ≤ 1` and positive rate
constants `k`, there exists `η : S → ℝ` whose exponential `exp η` is a positive equilibrium of
`θ`. -/
private lemma exists_log_equilibrium_on_linkageClass [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (θ : N.linkageGraph.ConnectedComponent)
    (hwr : N.IsWeaklyReversible) (hδθ : N.linkageClassDeficiency θ ≤ 1)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) :
    ∃ η : S → ℝ, N.linkageClassField θ k (fun s => Real.exp (η s)) = 0 := by
  classical
  have : Fintype θ.supp := Fintype.ofFinite θ.supp
  have hTθ : (∃ c ∈ θ.supp, IsTerminalComplex N c.1) ∧
      ∀ c ∈ θ.supp, ∀ c' ∈ θ.supp,
        IsTerminalComplex N c.1 → IsTerminalComplex N c'.1 →
          Relation.ReflTransGen N.Reacts c.1 c'.1 := by
    refine ⟨?_, fun c hc c' hc' _ _ =>
      reaches_of_mem_supp_of_isWeaklyReversible N hwr (a := ⟨c, hc⟩) (b := ⟨c', hc'⟩)⟩
    obtain ⟨c₀⟩ := θ.connected_toSimpleGraph.nonempty
    exact ⟨c₀.1, c₀.2, isTerminalComplex_of_isWeaklyReversible N hwr c₀.1.1⟩
  obtain ⟨_, ψ, hψ_ker, _, hψ_pos_t, _⟩ := lcLaplacian_ker_structure N θ hTθ hk
  have hψ_pos : ∀ c : θ.supp, 0 < ψ c := fun c =>
    hψ_pos_t c (isTerminalComplex_of_isWeaklyReversible N hwr c.1.1)
  -- Helper: any strictly positive `w` with `A *ᵥ w ∈ ker Y ∩ Δ` and `log w ⊥ (ker Y ∩ Δ)`
  -- produces `η : S → ℝ` with `N.linkageClassField θ k (exp η) = 0`.
  have hfrom_w : ∀ w : θ.supp → ℝ, (∀ c, 0 < w c) →
      lcLaplacian N θ k *ᵥ w ∈ LinearMap.ker (lcY N θ).mulVecLin →
      (∀ g ∈ LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ,
        ∑ c : θ.supp, g c * Real.log (w c) = 0) →
      ∃ η : S → ℝ, N.linkageClassField θ k (fun s => Real.exp (η s)) = 0 := by
    intro w hw_pos hw_ker horth
    obtain ⟨η, hη⟩ := exists_log_solution_on_linkageClass N θ (fun c => Real.log (w c)) horth
    refine ⟨η, ?_⟩
    obtain ⟨c₀⟩ := θ.connected_toSimpleGraph.nonempty
    let C : ℝ := (∏ s, Real.exp (η s) ^ c₀.1.1 s) / w c₀
    have hratio : ∀ c : θ.supp, ∏ s, Real.exp (η s) ^ c.1.1 s = C * w c := by
      -- `log (exp η ^ c) - log (w c)` is constant along reactions in `θ`, hence on all of `θ`.
      have hconst : ∀ a b : θ.supp,
          (∑ s : S, (a.1.1 s : ℝ) * η s) - Real.log (w a) =
          (∑ s : S, (b.1.1 s : ℝ) * η s) - Real.log (w b) := by
        intro a b
        obtain ⟨p⟩ := θ.connected_toSimpleGraph.preconnected a b
        induction p with
        | nil => rfl
        | @cons x y _ hadj _ ih =>
          rw [← ih]
          change N.linkageGraph.Adj x.1 y.1 at hadj
          rw [ReactionNetwork.linkageGraph_adj] at hadj
          rcases hadj with ⟨_, ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩⟩
          · have hlc := ReactionNetwork.linkageClassOf_eq_of_src_mem x.2 hr1
            have h := hη ⟨r, hlc⟩
            have hx : lcSrc N θ ⟨r, hlc⟩ = x := Subtype.ext (Subtype.ext hr1)
            have hy : lcProd N θ ⟨r, hlc⟩ = y := Subtype.ext (Subtype.ext hr2)
            rw [hx, hy] at h
            simp only [sub_mul, Finset.sum_sub_distrib, hr1, hr2] at h
            linarith
          · have hlc := ReactionNetwork.linkageClassOf_eq_of_src_mem y.2 hr1
            have h := hη ⟨r, hlc⟩
            have hy : lcSrc N θ ⟨r, hlc⟩ = y := Subtype.ext (Subtype.ext hr1)
            have hx : lcProd N θ ⟨r, hlc⟩ = x := Subtype.ext (Subtype.ext hr2)
            rw [hy, hx] at h
            simp only [sub_mul, Finset.sum_sub_distrib, hr1, hr2] at h
            linarith
      intro c
      have heq := hconst c c₀
      have hpow : ∀ d : θ.supp, ∏ s, Real.exp (η s) ^ d.1.1 s =
          Real.exp (∑ s : S, (d.1.1 s : ℝ) * η s) := fun d => by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun s _ => by rw [Real.exp_nat_mul]
      rw [hpow c]
      have h1 : (∑ s : S, (c.1.1 s : ℝ) * η s) =
          ((∑ s : S, (c₀.1.1 s : ℝ) * η s) - Real.log (w c₀)) + Real.log (w c) := by linarith
      rw [h1, Real.exp_add, Real.exp_sub, Real.exp_log (hw_pos c), Real.exp_log (hw_pos c₀),
        ← hpow c₀]
    rw [← lcY_mulVec_lcLaplacian_eq_linkageClassField]
    have hfun : (fun c : θ.supp => ∏ s, Real.exp (η s) ^ c.1.1 s) = C • w :=
      funext hratio
    rw [hfun, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw_ker
    rw [hw_ker, smul_zero]
  -- Split on `ker Y_θ ∩ Δ_θ = ⊥` (`δ_θ = 0`) vs 1-dimensional (`δ_θ = 1`).
  by_cases hbot : (LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ) = ⊥
  · refine hfrom_w ψ hψ_pos ?_ fun g hg => ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hψ_ker, Matrix.mulVec_zero]
    · have hg0 : g = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hg)
      simp [hg0]
  · have hdim_le : finrank ℝ ↥(LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ) ≤ 1 := by
      have h := linkageClassDeficiency_eq_finrank_ker_inf N θ
      omega
    have hex_g : ∃ g ∈ LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ, g ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot (eq_bot_iff.mpr fun z hz => (Submodule.mem_bot ℝ).mpr (hall z hz))
    obtain ⟨g, hg_mem, hg_ne⟩ := hex_g
    have hspan : Submodule.span ℝ {g} = LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem)) ?_
      rw [finrank_span_singleton hg_ne]
      have hpos : 0 < finrank ℝ ↥(LinearMap.ker (lcY N θ).mulVecLin ⊓ lcDelta N θ) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨g, hg_mem⟩, by simpa using hg_ne⟩
      omega
    -- Pick `u₀` with `A *ᵥ u₀ = g`, then center `u := u₀ - ((M₀ + m₀) / 2) • ψ`.
    have hg_range : g ∈ LinearMap.range (lcLaplacian N θ k).mulVecLin := by
      rw [lcLaplacian_range_eq_lcDelta N θ hTθ hk]
      exact hg_mem.2
    obtain ⟨u₀, hu₀⟩ := hg_range
    rw [Matrix.mulVecLin_apply] at hu₀
    have huniv_ne : (univ : Finset θ.supp).Nonempty :=
      let ⟨c₀⟩ := θ.connected_toSimpleGraph.nonempty; ⟨c₀, mem_univ c₀⟩
    obtain ⟨c_max, _, hc_max⟩ := Finset.exists_max_image univ (fun c => u₀ c / ψ c) huniv_ne
    obtain ⟨c_min, _, hc_min⟩ := Finset.exists_min_image univ (fun c => u₀ c / ψ c) huniv_ne
    let M₀ : ℝ := u₀ c_max / ψ c_max
    let m₀ : ℝ := u₀ c_min / ψ c_min
    have hmM : m₀ < M₀ := by
      rcases lt_or_eq_of_le (hc_max c_min (mem_univ c_min)) with hlt | heq
      · exact hlt
      · exfalso; apply hg_ne
        have hconst : u₀ = m₀ • ψ := by
          funext c
          have h1 : u₀ c / ψ c ≤ M₀ := hc_max c (mem_univ c)
          have h2 : m₀ ≤ u₀ c / ψ c := hc_min c (mem_univ c)
          have he : u₀ c / ψ c = m₀ := by linarith
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [← he, div_mul_cancel₀ _ (hψ_pos c).ne']
        rw [← hu₀, hconst, Matrix.mulVec_smul, hψ_ker, smul_zero]
    let u : θ.supp → ℝ := u₀ - ((M₀ + m₀) / 2) • ψ
    have hu_lap : lcLaplacian N θ k *ᵥ u = g := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu₀, hψ_ker, smul_zero, sub_zero]
    let R : ℝ := 2 / (M₀ - m₀)
    have hR_pos : 0 < R := div_pos two_pos (sub_pos.mpr hmM)
    have hratio_le : ∀ c : θ.supp, -(1 / R) ≤ u c / ψ c ∧ u c / ψ c ≤ 1 / R := fun c => by
      have h1 : m₀ ≤ u₀ c / ψ c := hc_min c (mem_univ c)
      have h2 : u₀ c / ψ c ≤ M₀ := hc_max c (mem_univ c)
      have hu_div : u c / ψ c = u₀ c / ψ c - (M₀ + m₀) / 2 := by
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_div,
          mul_div_cancel_right₀ _ (hψ_pos c).ne']
      have h1R : 1 / R = (M₀ - m₀) / 2 := by simp [R]
      rw [hu_div, h1R]; constructor <;> linarith
    have hw_pos : ∀ α : ℝ, -R < α → α < R → ∀ c : θ.supp, 0 < ψ c + α * u c := by
      intro α hα1 hα2 c
      obtain ⟨hl, hr⟩ := hratio_le c
      have hψc := hψ_pos c
      have hmul : -1 < α * (u c / ψ c) := by
        have habs : |α| < R := abs_lt.mpr ⟨hα1, hα2⟩
        have habs_u : |u c / ψ c| ≤ 1 / R := abs_le.mpr ⟨hl, hr⟩
        have hlt1 : |α * (u c / ψ c)| < 1 := by
          rw [abs_mul]
          calc |α| * |u c / ψ c| ≤ |α| * (1 / R) :=
                mul_le_mul_of_nonneg_left habs_u (abs_nonneg _)
            _ < R * (1 / R) := mul_lt_mul_of_pos_right habs (one_div_pos.mpr hR_pos)
            _ = 1 := mul_one_div_cancel hR_pos.ne'
        linarith [(abs_lt.mp hlt1).1]
      have : ψ c + α * u c = ψ c * (1 + α * (u c / ψ c)) := by
        field_simp [hψc.ne']
      rw [this]
      exact mul_pos hψc (by linarith)
    -- Boundary flux signs at `+R` and `-R`.
    have hZ_flux : ∀ (ε : ℝ) (hε : ε = R ∨ ε = -R),
        let Z : Finset θ.supp := univ.filter fun c => ψ c + ε * u c = 0
        Z.Nonempty ∧ Z ≠ univ ∧ 0 < ε * ∑ c ∈ Z, g c := by
      intro ε hε
      dsimp only
      let Z : Finset θ.supp := univ.filter fun c => ψ c + ε * u c = 0
      have hv_nn : ∀ c : θ.supp, 0 ≤ ψ c + ε * u c := fun c => by
        obtain ⟨hl, hr⟩ := hratio_le c
        have hψc := hψ_pos c
        have h1 : ψ c + ε * u c = ψ c * (1 + ε * (u c / ψ c)) := by
          field_simp [hψc.ne']
        rw [h1]
        refine mul_nonneg hψc.le ?_
        rcases hε with rfl | rfl
        · have := mul_le_mul_of_nonneg_left hl hR_pos.le
          rw [mul_neg, mul_one_div_cancel hR_pos.ne'] at this; linarith
        · have := mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hR_pos.le)
          rw [neg_mul, mul_one_div_cancel hR_pos.ne'] at this; linarith
      have hZ_ne : Z.Nonempty := by
        rcases hε with rfl | rfl
        · refine ⟨c_min, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          have hu_min : u c_min / ψ c_min = -(1 / R) := by
            simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_div,
              mul_div_cancel_right₀ _ (hψ_pos c_min).ne', R, m₀]
            field_simp [(sub_pos.mpr hmM).ne']; ring
          have h1 : u c_min = -(1 / R) * ψ c_min :=
            (div_eq_iff (hψ_pos c_min).ne').mp hu_min
          rw [h1]; field_simp [hR_pos.ne']; ring
        · refine ⟨c_max, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          have hu_max : u c_max / ψ c_max = 1 / R := by
            simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_div,
              mul_div_cancel_right₀ _ (hψ_pos c_max).ne', R, M₀]
            field_simp [(sub_pos.mpr hmM).ne']; ring
          have h1 : u c_max = (1 / R) * ψ c_max :=
            (div_eq_iff (hψ_pos c_max).ne').mp hu_max
          rw [h1]; field_simp [hR_pos.ne']; ring
      have hZ_proper : Z ≠ univ := by
        intro huniv
        have hzero : ψ + ε • u = 0 := by
          funext c
          have hcZ : c ∈ Z := huniv ▸ mem_univ c
          exact (Finset.mem_filter.mp hcZ).2
        have hL0 : lcLaplacian N θ k *ᵥ (ψ + ε • u) = 0 := by rw [hzero, Matrix.mulVec_zero]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hψ_ker, zero_add, hu_lap] at hL0
        have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> linarith
        exact hg_ne ((smul_eq_zero.mp hL0).resolve_left hε_ne)
      -- Since `θ` is weakly reversible, there is a reaction entering `Z` from `Zᶜ`.
      have hZ_enter : ∃ r : {r // N.linkageClassOf r = θ},
          lcSrc N θ r ∉ Z ∧ lcProd N θ r ∈ Z := by
        obtain ⟨z, hz⟩ := hZ_ne
        have hne_c : ∃ y : θ.supp, y ∉ Z := by
          by_contra hall; push Not at hall
          exact hZ_proper (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨y, hy⟩ := hne_c
        have hpath := reaches_of_mem_supp_of_isWeaklyReversible N hwr (a := y) (b := z)
        have haux : ∀ {a b : S → ℕ}, Relation.ReflTransGen N.Reacts a b →
            ∀ (ha : ∃ h, (⟨a, h⟩ : N.complexes) ∈ θ.supp)
              (hb : ∃ h, (⟨b, h⟩ : N.complexes) ∈ θ.supp),
              (⟨⟨a, ha.1⟩, ha.2⟩ : θ.supp) ∉ Z → (⟨⟨b, hb.1⟩, hb.2⟩ : θ.supp) ∈ Z →
              ∃ r : {r // N.linkageClassOf r = θ}, lcSrc N θ r ∉ Z ∧ lcProd N θ r ∈ Z := by
          intro a b hab
          induction hab using Relation.ReflTransGen.head_induction_on with
          | refl => intro ha hb hna hnb; exact absurd hnb hna
          | head hstep _ ih =>
            intro ha hb hna hnb
            obtain ⟨r, rfl, rfl⟩ := hstep
            have hlc := ReactionNetwork.linkageClassOf_eq_of_src_mem ha.2 rfl
            have hmid : ∃ h, (⟨N.prod r, h⟩ : N.complexes) ∈ θ.supp :=
              ⟨ReactionNetwork.prod_mem_complexes r,
                (N.linkageClassOf_prod r).trans hlc⟩
            by_cases hm : lcProd N θ ⟨r, hlc⟩ ∈ Z
            · exact ⟨⟨r, hlc⟩, hna, hm⟩
            · exact ih hmid hb hm hnb
        exact haux hpath ⟨y.1.2, y.2⟩ ⟨z.1.2, z.2⟩ hy hz
      have hflux_pos : 0 < ε * ∑ c ∈ Z, g c := by
        have hsum : ∑ c ∈ Z, (lcLaplacian N θ k *ᵥ (ψ + ε • u)) c = ε * ∑ c ∈ Z, g c := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hψ_ker, zero_add, hu_lap]
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [← hsum, sum_lcLaplacian_mulVec_subset]
        have hnn : ∀ r ∈ (univ : Finset {r // N.linkageClassOf r = θ}),
            0 ≤ k r.1 * (ψ + ε • u) (lcSrc N θ r) *
              ((if lcProd N θ r ∈ Z then (1 : ℝ) else 0) -
               (if lcSrc N θ r ∈ Z then (1 : ℝ) else 0)) := by
          intro r _
          by_cases hs : lcSrc N θ r ∈ Z
          · have h0 : (ψ + ε • u) (lcSrc N θ r) = 0 := (Finset.mem_filter.mp hs).2
            simp [h0]
          · by_cases hp : lcProd N θ r ∈ Z
            · simp only [hs, hp, ↓reduceIte, sub_zero, mul_one]
              exact mul_nonneg (hk r.1).le (hv_nn _)
            · simp [hs, hp]
        obtain ⟨r₀, hs₀, hp₀⟩ := hZ_enter
        have hpos₀ : 0 < k r₀.1 * (ψ + ε • u) (lcSrc N θ r₀) *
            ((if lcProd N θ r₀ ∈ Z then (1 : ℝ) else 0) -
             (if lcSrc N θ r₀ ∈ Z then (1 : ℝ) else 0)) := by
          simp only [hs₀, hp₀, ↓reduceIte, sub_zero, mul_one]
          have hne0 : (ψ + ε • u) (lcSrc N θ r₀) ≠ 0 := fun h =>
            hs₀ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
          exact mul_pos (hk r₀.1) (lt_of_le_of_ne (hv_nn _) hne0.symm)
        convert Finset.sum_pos' hnn ⟨r₀, mem_univ r₀, hpos₀⟩
      exact ⟨hZ_ne, hZ_proper, hflux_pos⟩
    -- Define `F(α) = ∑ c, g c * log(ψ c + α * u c)` on `(-R, R)`.
    let F : ℝ → ℝ := fun α => ∑ c : θ.supp, g c * Real.log (ψ c + α * u c)
    -- Exhibit `α₁ ∈ (0, R)` with `F α₁ ≤ 0`.
    have hex_neg : ∃ α₁ : ℝ, 0 < α₁ ∧ α₁ < R ∧ F α₁ ≤ 0 := by
      let Zp : Finset θ.supp := univ.filter fun c => ψ c + R * u c = 0
      obtain ⟨_, _, hflux_p⟩ := hZ_flux R (Or.inl rfl)
      have hSp : 0 < ∑ c ∈ Zp, g c := by nlinarith
      -- Bound the non-`Zp` terms uniformly for `α ∈ (0, R)`.
      have hnonZ_pos : ∀ c : θ.supp, c ∉ Zp → 0 < ψ c + R * u c := fun c hc => by
        have hnn : 0 ≤ ψ c + R * u c := by
          obtain ⟨hl, _⟩ := hratio_le c
          have hψc := hψ_pos c
          have h1 : ψ c + R * u c = ψ c * (1 + R * (u c / ψ c)) := by
            field_simp [hψc.ne']
          rw [h1]
          have := mul_le_mul_of_nonneg_left hl hR_pos.le
          rw [mul_neg, mul_one_div_cancel hR_pos.ne'] at this
          exact mul_nonneg hψc.le (by linarith)
        exact lt_of_le_of_ne hnn (fun h => hc (Finset.mem_filter.mpr ⟨mem_univ _, h.symm⟩))
      let B : θ.supp → ℝ := fun c =>
        if hc : c ∈ Zp then |g c * Real.log (ψ c / R)|
        else |g c| * max |Real.log (min (ψ c) (ψ c + R * u c))|
                         |Real.log (max (ψ c) (ψ c + R * u c))|
      let C : ℝ := ∑ c : θ.supp, B c
      have hF_ub : ∀ α : ℝ, 0 < α → α < R →
          F α ≤ (∑ c ∈ Zp, g c) * Real.log (R - α) + C := by
        intro α hα1 hα2
        have hsplit : F α = (∑ c ∈ Zp, g c * Real.log (ψ c + α * u c)) +
            (∑ c ∈ Zpᶜ, g c * Real.log (ψ c + α * u c)) :=
          (Finset.sum_add_sum_compl Zp _).symm
        have hZp_eq : ∑ c ∈ Zp, g c * Real.log (ψ c + α * u c) =
            (∑ c ∈ Zp, g c) * Real.log (R - α) +
            ∑ c ∈ Zp, g c * Real.log (ψ c / R) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc0 : ψ c + R * u c = 0 := (Finset.mem_filter.mp hc).2
          have hu_eq' : u c = -(ψ c / R) := by
            rw [← neg_div, eq_div_iff hR_pos.ne']; linarith
          have hlin : ψ c + α * u c = (R - α) * (ψ c / R) := by
            rw [hu_eq']; field_simp [hR_pos.ne']; ring
          rw [hlin, Real.log_mul (sub_pos.mpr hα2).ne' (div_pos (hψ_pos c) hR_pos).ne']
          ring
        have hZp_le : ∑ c ∈ Zp, g c * Real.log (ψ c / R) ≤ ∑ c ∈ Zp, B c :=
          Finset.sum_le_sum fun c hc => by
            simp only [B, hc, ↓reduceDIte]; exact le_abs_self _
        have hcompl_le : ∑ c ∈ Zpᶜ, g c * Real.log (ψ c + α * u c) ≤ ∑ c ∈ Zpᶜ, B c := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc_not : c ∉ Zp := Finset.mem_compl.mp hc
          have hmin_pos : 0 < min (ψ c) (ψ c + R * u c) := lt_min (hψ_pos c) (hnonZ_pos c hc_not)
          have hlo : min (ψ c) (ψ c + R * u c) ≤ ψ c + α * u c := by
            rcases le_total 0 (u c) with hu | hu
            · exact le_trans (min_le_left _ _) (by nlinarith)
            · exact le_trans (min_le_right _ _) (by nlinarith)
          have hhi : ψ c + α * u c ≤ max (ψ c) (ψ c + R * u c) := by
            rcases le_total 0 (u c) with hu | hu
            · exact le_trans (by nlinarith) (le_max_right _ _)
            · exact le_trans (by nlinarith) (le_max_left _ _)
          have hlog_lo : Real.log (min (ψ c) (ψ c + R * u c)) ≤ Real.log (ψ c + α * u c) :=
            Real.log_le_log hmin_pos hlo
          have hlog_hi : Real.log (ψ c + α * u c) ≤ Real.log (max (ψ c) (ψ c + R * u c)) :=
            Real.log_le_log (lt_of_lt_of_le hmin_pos hlo) hhi
          have habs_log : |Real.log (ψ c + α * u c)| ≤
              max |Real.log (min (ψ c) (ψ c + R * u c))|
                  |Real.log (max (ψ c) (ψ c + R * u c))| := by
            rw [abs_le]; constructor
            · linarith [neg_abs_le (Real.log (min (ψ c) (ψ c + R * u c))),
                le_max_left |Real.log (min (ψ c) (ψ c + R * u c))|
                            |Real.log (max (ψ c) (ψ c + R * u c))|]
            · linarith [le_abs_self (Real.log (max (ψ c) (ψ c + R * u c))),
                le_max_right |Real.log (min (ψ c) (ψ c + R * u c))|
                             |Real.log (max (ψ c) (ψ c + R * u c))|]
          simp only [B, hc_not, ↓reduceDIte]
          calc g c * Real.log (ψ c + α * u c)
              ≤ |g c * Real.log (ψ c + α * u c)| := le_abs_self _
            _ = |g c| * |Real.log (ψ c + α * u c)| := abs_mul _ _
            _ ≤ |g c| * max |Real.log (min (ψ c) (ψ c + R * u c))|
                            |Real.log (max (ψ c) (ψ c + R * u c))| :=
                mul_le_mul_of_nonneg_left habs_log (abs_nonneg _)
        have hC_eq : (∑ c ∈ Zp, B c) + (∑ c ∈ Zpᶜ, B c) = C := Finset.sum_add_sum_compl Zp B
        linarith
      let δ : ℝ := min (R / 2) (Real.exp (-((|C| + 1) / (∑ c ∈ Zp, g c))))
      have hδ_pos : 0 < δ := lt_min (half_pos hR_pos) (Real.exp_pos _)
      have hδ_lt : δ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨R - δ, sub_pos.mpr hδ_lt, by linarith, ?_⟩
      have hlog_le : Real.log (R - (R - δ)) ≤ -((|C| + 1) / (∑ c ∈ Zp, g c)) := by
        rw [sub_sub_cancel]
        calc Real.log δ ≤ Real.log (Real.exp (-((|C| + 1) / (∑ c ∈ Zp, g c)))) :=
              Real.log_le_log hδ_pos (min_le_right _ _)
          _ = -((|C| + 1) / (∑ c ∈ Zp, g c)) := Real.log_exp _
      have hmul_le : (∑ c ∈ Zp, g c) * Real.log (R - (R - δ)) ≤ -(|C| + 1) := by
        have := mul_le_mul_of_nonneg_left hlog_le hSp.le
        rw [mul_neg, mul_div_cancel₀ _ hSp.ne'] at this
        exact this
      linarith [hF_ub (R - δ) (sub_pos.mpr hδ_lt) (by linarith), le_abs_self C]
    -- Symmetrically exhibit `α₀ ∈ (-R, 0)` with `0 ≤ F α₀`.
    have hex_pos : ∃ α₀ : ℝ, -R < α₀ ∧ α₀ < 0 ∧ 0 ≤ F α₀ := by
      let Zm : Finset θ.supp := univ.filter fun c => ψ c + (-R) * u c = 0
      obtain ⟨_, _, hflux_m⟩ := hZ_flux (-R) (Or.inr rfl)
      have hSm : ∑ c ∈ Zm, g c < 0 := by nlinarith
      have hnonZ_pos : ∀ c : θ.supp, c ∉ Zm → 0 < ψ c + (-R) * u c := fun c hc => by
        have hnn : 0 ≤ ψ c + (-R) * u c := by
          obtain ⟨_, hr⟩ := hratio_le c
          have hψc := hψ_pos c
          have h1 : ψ c + (-R) * u c = ψ c * (1 + (-R) * (u c / ψ c)) := by
            field_simp [hψc.ne']
          rw [h1]
          have := mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hR_pos.le)
          rw [neg_mul, mul_one_div_cancel hR_pos.ne'] at this
          exact mul_nonneg hψc.le (by linarith)
        exact lt_of_le_of_ne hnn (fun h => hc (Finset.mem_filter.mpr ⟨mem_univ _, h.symm⟩))
      let B : θ.supp → ℝ := fun c =>
        if hc : c ∈ Zm then |g c * Real.log (ψ c / R)|
        else |g c| * max |Real.log (min (ψ c) (ψ c + (-R) * u c))|
                         |Real.log (max (ψ c) (ψ c + (-R) * u c))|
      let C : ℝ := ∑ c : θ.supp, B c
      have hF_lb : ∀ α : ℝ, -R < α → α < 0 →
          (∑ c ∈ Zm, g c) * Real.log (α + R) - C ≤ F α := by
        intro α hα1 hα2
        have hsplit : F α = (∑ c ∈ Zm, g c * Real.log (ψ c + α * u c)) +
            (∑ c ∈ Zmᶜ, g c * Real.log (ψ c + α * u c)) :=
          (Finset.sum_add_sum_compl Zm _).symm
        have hZm_eq : ∑ c ∈ Zm, g c * Real.log (ψ c + α * u c) =
            (∑ c ∈ Zm, g c) * Real.log (α + R) +
            ∑ c ∈ Zm, g c * Real.log (ψ c / R) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc0 : ψ c + (-R) * u c = 0 := (Finset.mem_filter.mp hc).2
          have hu_eq' : u c = ψ c / R := by
            rw [eq_div_iff hR_pos.ne']; linarith
          have hlin : ψ c + α * u c = (α + R) * (ψ c / R) := by
            rw [hu_eq']; field_simp [hR_pos.ne']; ring
          rw [hlin, Real.log_mul (by linarith) (div_pos (hψ_pos c) hR_pos).ne']
          ring
        have hZm_ge : -(∑ c ∈ Zm, B c) ≤ ∑ c ∈ Zm, g c * Real.log (ψ c / R) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun c hc => by
            simp only [B, hc, ↓reduceDIte]; exact neg_abs_le _
        have hcompl_ge : -(∑ c ∈ Zmᶜ, B c) ≤ ∑ c ∈ Zmᶜ, g c * Real.log (ψ c + α * u c) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun c hc => ?_
          have hc_not : c ∉ Zm := Finset.mem_compl.mp hc
          have hmin_pos : 0 < min (ψ c) (ψ c + (-R) * u c) :=
            lt_min (hψ_pos c) (hnonZ_pos c hc_not)
          have hlo : min (ψ c) (ψ c + (-R) * u c) ≤ ψ c + α * u c := by
            rcases le_total 0 (u c) with hu | hu
            · exact le_trans (min_le_right _ _) (by nlinarith)
            · exact le_trans (min_le_left _ _) (by nlinarith)
          have hhi : ψ c + α * u c ≤ max (ψ c) (ψ c + (-R) * u c) := by
            rcases le_total 0 (u c) with hu | hu
            · exact le_trans (by nlinarith) (le_max_left _ _)
            · exact le_trans (by nlinarith) (le_max_right _ _)
          have hlog_lo : Real.log (min (ψ c) (ψ c + (-R) * u c)) ≤ Real.log (ψ c + α * u c) :=
            Real.log_le_log hmin_pos hlo
          have hlog_hi : Real.log (ψ c + α * u c) ≤ Real.log (max (ψ c) (ψ c + (-R) * u c)) :=
            Real.log_le_log (lt_of_lt_of_le hmin_pos hlo) hhi
          have habs_log : |Real.log (ψ c + α * u c)| ≤
              max |Real.log (min (ψ c) (ψ c + (-R) * u c))|
                  |Real.log (max (ψ c) (ψ c + (-R) * u c))| := by
            rw [abs_le]; constructor
            · linarith [neg_abs_le (Real.log (min (ψ c) (ψ c + (-R) * u c))),
                le_max_left |Real.log (min (ψ c) (ψ c + (-R) * u c))|
                            |Real.log (max (ψ c) (ψ c + (-R) * u c))|]
            · linarith [le_abs_self (Real.log (max (ψ c) (ψ c + (-R) * u c))),
                le_max_right |Real.log (min (ψ c) (ψ c + (-R) * u c))|
                             |Real.log (max (ψ c) (ψ c + (-R) * u c))|]
          simp only [B, hc_not, ↓reduceDIte]
          have h1 : |g c * Real.log (ψ c + α * u c)| ≤
              |g c| * max |Real.log (min (ψ c) (ψ c + (-R) * u c))|
                          |Real.log (max (ψ c) (ψ c + (-R) * u c))| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs_log (abs_nonneg _)
          linarith [neg_abs_le (g c * Real.log (ψ c + α * u c))]
        have hC_eq : (∑ c ∈ Zm, B c) + (∑ c ∈ Zmᶜ, B c) = C := Finset.sum_add_sum_compl Zm B
        linarith
      let δ : ℝ := min (R / 2) (Real.exp (-((|C| + 1) / (-(∑ c ∈ Zm, g c)))))
      have hδ_pos : 0 < δ := lt_min (half_pos hR_pos) (Real.exp_pos _)
      have hδ_lt : δ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨-R + δ, by linarith, by linarith, ?_⟩
      have hlog_le : Real.log (-R + δ + R) ≤ -((|C| + 1) / (-(∑ c ∈ Zm, g c))) := by
        rw [show -R + δ + R = δ by ring]
        calc Real.log δ ≤ Real.log (Real.exp (-((|C| + 1) / (-(∑ c ∈ Zm, g c))))) :=
              Real.log_le_log hδ_pos (min_le_right _ _)
          _ = -((|C| + 1) / (-(∑ c ∈ Zm, g c))) := Real.log_exp _
      have hmul_ge : |C| + 1 ≤ (∑ c ∈ Zm, g c) * Real.log (-R + δ + R) := by
        have hneg_pos : 0 < -(∑ c ∈ Zm, g c) := neg_pos.mpr hSm
        have := mul_le_mul_of_nonpos_left hlog_le hSm.le
        have hcancel : (∑ c ∈ Zm, g c) * -((|C| + 1) / -(∑ c ∈ Zm, g c)) = |C| + 1 := by
          rw [div_neg, neg_neg, mul_div_cancel₀ _ hSm.ne]
        linarith
      linarith [hF_lb (-R + δ) (by linarith) (by linarith), le_abs_self C]
    obtain ⟨α₀, hα₀_lo, hα₀_hi, hF₀⟩ := hex_pos
    obtain ⟨α₁, hα₁_lo, hα₁_hi, hF₁⟩ := hex_neg
    have hcont : ContinuousOn F (Set.Icc α₀ α₁) := by
      have hterm_cont : ∀ c : θ.supp,
          ContinuousOn (fun α => g c * Real.log (ψ c + α * u c)) (Set.Icc α₀ α₁) := fun c =>
        continuousOn_const.mul (ContinuousOn.log
          (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
          fun α hα => (hw_pos α (lt_of_lt_of_le hα₀_lo hα.1) (lt_of_le_of_lt hα.2 hα₁_hi) c).ne')
      change ContinuousOn (fun α => ∑ c ∈ (univ : Finset θ.supp),
        g c * Real.log (ψ c + α * u c)) (Set.Icc α₀ α₁)
      induction (univ : Finset θ.supp) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_cont a).add ih
    obtain ⟨αstar, hαstar_mem, hFstar⟩ := intermediate_value_Icc' (by linarith : α₀ ≤ α₁) hcont
      ⟨hF₁, hF₀⟩
    have hlo : -R < αstar := lt_of_lt_of_le hα₀_lo hαstar_mem.1
    have hhi : αstar < R := lt_of_le_of_lt hαstar_mem.2 hα₁_hi
    refine hfrom_w (fun c => ψ c + αstar * u c) (hw_pos αstar hlo hhi) ?_ ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hfun : (fun c => ψ c + αstar * u c) = ψ + αstar • u := rfl
      rw [hfun, Matrix.mulVec_add, Matrix.mulVec_smul, hψ_ker, zero_add, hu_lap, Matrix.mulVec_smul]
      have hg0 : lcY N θ *ᵥ g = 0 := hg_mem.1
      rw [hg0, smul_zero]
    · intro g' hg'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hg')
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      change c * F αstar = 0
      rw [hFstar, mul_zero]

/-! ### Section 5: Gluing independent linkage-class log solutions -/

/-- Under `iSupIndep N.linkageClassStoichiometricSubspace`, per-linkage-class vectors `η_θ` glue
into a single `η : S → ℝ` whose inner product with every reaction vector of `θ` agrees with `η_θ`.
-/
private lemma glue_log_solutions [Fintype S]
    (N : ReactionNetwork S ρ) [Finite N.linkageGraph.ConnectedComponent]
    (hind : iSupIndep N.linkageClassStoichiometricSubspace)
    (ηs : N.linkageGraph.ConnectedComponent → S → ℝ) :
    ∃ η : S → ℝ, ∀ θ : N.linkageGraph.ConnectedComponent, ∀ r : ρ, N.linkageClassOf r = θ →
      ∑ s : S, ((N.prod r s : ℝ) - N.src r s) * η s =
        ∑ s : S, ((N.prod r s : ℝ) - N.src r s) * ηs θ s := by
  classical
  have : Fintype N.linkageGraph.ConnectedComponent := Fintype.ofFinite _
  let p := N.linkageClassStoichiometricSubspace
  let L : (∀ θ, p θ) →ₗ[ℝ] N.stoichiometricSubspace :=
    { toFun := fun v => ⟨∑ θ, (v θ : S → ℝ), by
        rw [ReactionNetwork.stoichiometricSubspace_eq_iSup]
        exact Submodule.sum_mem _ fun θ _ => Submodule.mem_iSup_of_mem θ (v θ).2⟩
      map_add' := fun u v => Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun a v => Subtype.ext (by simp [Finset.smul_sum]) }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : ∑ θ : N.linkageGraph.ConnectedComponent, (v θ : S → ℝ) = 0 :=
      congrArg Subtype.val hv
    funext θ
    exact Subtype.ext ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind univ
      (fun θ => (v θ : S → ℝ)) (fun θ _ => (v θ).2) hv0 θ (mem_univ θ))
  have hL_surj : Function.Surjective L := by
    rintro ⟨w, hw⟩
    rw [ReactionNetwork.stoichiometricSubspace_eq_iSup] at hw
    have hrange : LinearMap.range (N.stoichiometricSubspace.subtype.comp L) =
        ⨆ θ, p θ := by
      refine le_antisymm ?_ (iSup_le fun θ x hx => ⟨Pi.single θ ⟨x, hx⟩, ?_⟩)
      · rintro _ ⟨v, rfl⟩
        exact Submodule.sum_mem _ fun θ _ => Submodule.mem_iSup_of_mem θ (v θ).2
      · change ∑ j, ((Pi.single (M := fun j => p j) θ ⟨x, hx⟩ j : p j) : S → ℝ) = x
        rw [Finset.sum_eq_single θ
          (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; rfl)
          (fun h => absurd (mem_univ θ) h), Pi.single_eq_same]
    obtain ⟨v, hv⟩ := hrange.symm ▸ hw
    exact ⟨v, Subtype.ext hv⟩
  let e : (∀ θ, p θ) ≃ₗ[ℝ] N.stoichiometricSubspace := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let φ : N.stoichiometricSubspace →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ θ, ∑ s : S, ((e.symm w θ : S → ℝ) s) * ηs θ s
      map_add' := fun w₁ w₂ => by
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a w => by
        simp only [map_smul, Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum, RingHom.id_apply] }
  obtain ⟨Φ, hΦ⟩ := φ.exists_extend
  refine ⟨fun s => Φ (Pi.single s 1), fun θ r hr => ?_⟩
  let vr : S → ℝ := fun s => (N.prod r s : ℝ) - N.src r s
  have hvr_p : vr ∈ p θ := ReactionNetwork.reactionVector_mem_linkageClassStoichiometricSubspace hr
  have hvr_S : vr ∈ N.stoichiometricSubspace :=
    ReactionNetwork.linkageClassStoichiometricSubspace_le θ hvr_p
  have hΦ_vr : Φ vr = ∑ s : S, vr s * Φ (Pi.single s 1) := by
    conv_lhs => rw [pi_eq_sum_univ vr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have he_single : e (Pi.single (M := fun j => p j) θ ⟨vr, hvr_p⟩) = ⟨vr, hvr_S⟩ := by
    apply Subtype.ext
    change ∑ j, ((Pi.single (M := fun j => p j) θ ⟨vr, hvr_p⟩ j : p j) : S → ℝ) = vr
    rw [Finset.sum_eq_single θ
      (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; rfl)
      (fun h => absurd (mem_univ θ) h), Pi.single_eq_same]
  have hsymm : e.symm ⟨vr, hvr_S⟩ = Pi.single θ ⟨vr, hvr_p⟩ := by
    rw [← he_single, LinearEquiv.symm_apply_apply]
  have hval : Φ vr = φ ⟨vr, hvr_S⟩ := LinearMap.congr_fun hΦ ⟨vr, hvr_S⟩
  rw [← hΦ_vr, hval]
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hsymm]
  rw [Finset.sum_eq_single θ
    (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (mem_univ θ) h), Pi.single_eq_same]

end PrivateHelpers

/-! ### Public Theorems -/

/-- **Deficiency-one theorem, uniqueness** (Feinberg 1987, Theorem 6.2.1). Let the network have
finitely many species (`[Fintype S]`), reactions (`[Fintype ρ]`) and linkage classes. Suppose
each linkage class contains just one terminal strong linkage class, every linkage-class
deficiency is at most one, and the linkage-class deficiencies sum to the deficiency of the
network. Then for all positive rate constants `k`, two positive steady states `x` and `y` of the
mass-action system whose difference lies in the stoichiometric subspace (the same positive
stoichiometric compatibility class) are equal.

Source: M. Feinberg, Chem. Eng. Sci. 42 (1987) 2229–2268, Theorem 6.2.1.

Source: M. D. Johnston, J. Math. Chem. 54 (2016) 1612–1631, Theorem 2.2 (arXiv:1602.08396v2), the
case of natural-number coefficients. -/
theorem eq_of_pos_steadyState [Fintype S] [Fintype ρ]
    (hT : OneTerminalClassPerLinkageClass N)
    [Fintype N.linkageGraph.ConnectedComponent] (hδ : ∀ θ, N.linkageClassDeficiency θ ≤ 1)
    (hsum : ∑ θ, N.linkageClassDeficiency θ = N.deficiency)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x y : S → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxy : x - y ∈ N.stoichiometricSubspace) (hxe : N.massActionField k x = 0)
    (hye : N.massActionField k y = 0) :
    x = y := by
  have hx_lc := (N.massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum).mp hxe
  have hy_lc := (N.massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum).mp hye
  have horth : ∀ v ∈ N.stoichiometricSubspace,
      (fun s => Real.log (x s) - Real.log (y s)) ⬝ᵥ v = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [dotProduct_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [dotProduct_smul, ha, smul_zero]) hv
    rintro _ ⟨r, rfl⟩
    exact log_orthogonal_on_linkageClass N (N.linkageClassOf r) (hT _) (hδ _) hk hx hy
      (hx_lc _) (hy_lc _) r rfl
  exact eq_of_sub_mem_log_orthogonal hx hy hxy horth

/-- **Deficiency-one theorem, weakly reversible case** (Feinberg 1987, Theorem 6.2.1). Let the
network have finitely many species (`[Fintype S]`), reactions (`[Fintype ρ]`) and linkage
classes. Suppose each linkage class contains just one terminal strong linkage class, every
linkage-class deficiency is at most one, the linkage-class deficiencies sum to the deficiency of
the network, and the network is weakly reversible. Then for all positive rate constants `k` and
every positive state `x₀` there is exactly one positive steady state `x` of the mass-action
system with `x - x₀` in the stoichiometric subspace.

Source: M. Feinberg, Chem. Eng. Sci. 42 (1987) 2229–2268, Theorem 6.2.1.

Source: M. D. Johnston, J. Math. Chem. 54 (2016) 1612–1631, Theorem 2.2 (arXiv:1602.08396v2), the
case of natural-number coefficients. -/
theorem existsUnique_pos_steadyState_of_isWeaklyReversible [Fintype S] [Fintype ρ]
    (hT : OneTerminalClassPerLinkageClass N)
    [Fintype N.linkageGraph.ConnectedComponent] (hδ : ∀ θ, N.linkageClassDeficiency θ ≤ 1)
    (hsum : ∑ θ, N.linkageClassDeficiency θ = N.deficiency)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x₀ : S → ℝ}
    (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! x : S → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k x = 0 := by
  classical
  -- Step 1: obtain a positive equilibrium `exp (ηs θ)` on each linkage class `θ`.
  have hex_lc : ∀ θ : N.linkageGraph.ConnectedComponent,
      ∃ η : S → ℝ, N.linkageClassField θ k (fun s => Real.exp (η s)) = 0 := fun θ =>
    exists_log_equilibrium_on_linkageClass N θ hwr (hδ θ) hk
  choose ηs hηs using hex_lc
  -- Step 2: glue across independent linkage classes to get one global positive steady state `x*`.
  have hind := N.sum_linkageClassDeficiency_eq_iff.mp hsum
  obtain ⟨η, hη⟩ := glue_log_solutions N hind ηs
  let xstar : S → ℝ := fun s => Real.exp (η s)
  have hxstar_pos : ∀ s, 0 < xstar s := fun s => Real.exp_pos (η s)
  -- Helper: if `log x - log y ⊥ 𝒮_θ`, then `linkageClassField θ k x` is a scalar multiple of
  -- `linkageClassField θ k y`.
  have hscale_lc : ∀ (θ : N.linkageGraph.ConnectedComponent) {a b : S → ℝ},
      (∀ s, 0 < a s) → (∀ s, 0 < b s) →
      (∀ r : ρ, N.linkageClassOf r = θ →
        ∑ s : S, ((N.prod r s : ℝ) - N.src r s) * (Real.log (a s) - Real.log (b s)) = 0) →
      N.linkageClassField θ k b = 0 → N.linkageClassField θ k a = 0 := by
    intro θ a b ha hb horth hbe
    have : Fintype θ.supp := Fintype.ofFinite θ.supp
    obtain ⟨c₀⟩ := θ.connected_toSimpleGraph.nonempty
    let C : ℝ := (∏ s, a s ^ c₀.1.1 s) / (∏ s, b s ^ c₀.1.1 s)
    have hconst : ∀ c d : θ.supp,
        (∏ s, a s ^ c.1.1 s) / (∏ s, b s ^ c.1.1 s) =
        (∏ s, a s ^ d.1.1 s) / (∏ s, b s ^ d.1.1 s) := by
      intro c d
      obtain ⟨p⟩ := θ.connected_toSimpleGraph.preconnected c d
      induction p with
      | nil => rfl
      | @cons u v _ hadj _ ih =>
        rw [← ih]
        change N.linkageGraph.Adj u.1 v.1 at hadj
        rw [ReactionNetwork.linkageGraph_adj] at hadj
        have hstep : ∀ (r : ρ), N.linkageClassOf r = θ →
            (∏ s, a s ^ N.prod r s) / (∏ s, b s ^ N.prod r s) =
            (∏ s, a s ^ N.src r s) / (∏ s, b s ^ N.src r s) := by
          intro r hr
          have h0 := horth r hr
          have hpos_p : 0 < (∏ s, a s ^ N.prod r s) / (∏ s, b s ^ N.prod r s) :=
            div_pos (Finset.prod_pos fun s _ => pow_pos (ha s) _)
              (Finset.prod_pos fun s _ => pow_pos (hb s) _)
          have hpos_s : 0 < (∏ s, a s ^ N.src r s) / (∏ s, b s ^ N.src r s) :=
            div_pos (Finset.prod_pos fun s _ => pow_pos (ha s) _)
              (Finset.prod_pos fun s _ => pow_pos (hb s) _)
          apply Real.log_injOn_pos hpos_p hpos_s
          rw [Real.log_div (Finset.prod_pos fun s _ => pow_pos (ha s) _).ne'
                (Finset.prod_pos fun s _ => pow_pos (hb s) _).ne',
              Real.log_div (Finset.prod_pos fun s _ => pow_pos (ha s) _).ne'
                (Finset.prod_pos fun s _ => pow_pos (hb s) _).ne',
              Real.log_prod fun s _ => (pow_pos (ha s) _).ne',
              Real.log_prod fun s _ => (pow_pos (hb s) _).ne',
              Real.log_prod fun s _ => (pow_pos (ha s) _).ne',
              Real.log_prod fun s _ => (pow_pos (hb s) _).ne']
          simp_rw [Real.log_pow]
          have hdiff : (∑ s : S, (N.prod r s : ℝ) * Real.log (a s)) -
              (∑ s : S, (N.prod r s : ℝ) * Real.log (b s)) -
              ((∑ s : S, (N.src r s : ℝ) * Real.log (a s)) -
              (∑ s : S, (N.src r s : ℝ) * Real.log (b s))) =
              ∑ s : S, ((N.prod r s : ℝ) - N.src r s) * (Real.log (a s) - Real.log (b s)) := by
            simp only [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
          linarith
        rcases hadj with ⟨_, ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩⟩
        · have hlc := ReactionNetwork.linkageClassOf_eq_of_src_mem u.2 hr1
          rw [← hr1, ← hr2]; exact (hstep r hlc).symm
        · have hlc := ReactionNetwork.linkageClassOf_eq_of_src_mem v.2 hr1
          rw [← hr1, ← hr2]; exact hstep r hlc
    have hfun : (fun c : θ.supp => ∏ s, a s ^ c.1.1 s) =
        C • (fun c : θ.supp => ∏ s, b s ^ c.1.1 s) := by
      funext c
      simp only [Pi.smul_apply, smul_eq_mul, C]
      rw [← hconst c c₀, div_mul_cancel₀ _ (Finset.prod_pos fun s _ => pow_pos (hb s) _).ne']
    rw [← lcY_mulVec_lcLaplacian_eq_linkageClassField, hfun, Matrix.mulVec_smul, Matrix.mulVec_smul,
      lcY_mulVec_lcLaplacian_eq_linkageClassField, hbe, smul_zero]
  have hxstar_lc : ∀ θ : N.linkageGraph.ConnectedComponent, N.linkageClassField θ k xstar = 0 := by
    intro θ
    refine hscale_lc θ hxstar_pos (fun s => Real.exp_pos (ηs θ s)) (fun r hr => ?_) (hηs θ)
    have h := hη θ r hr
    simp only [xstar, Real.log_exp]
    have hsub : ∑ s : S, ((N.prod r s : ℝ) - N.src r s) * (η s - ηs θ s) =
        (∑ s : S, ((N.prod r s : ℝ) - N.src r s) * η s) -
        (∑ s : S, ((N.prod r s : ℝ) - N.src r s) * ηs θ s) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  -- Step 3: apply Birch's existence theorem to transport `xstar` into `x₀ + 𝒮`.
  obtain ⟨x, hx_pos, hx_sub, hx_orth⟩ :=
    exists_pos_sub_mem_log_orthogonal N.stoichiometricSubspace hxstar_pos hx₀
  have hx_eq : N.massActionField k x = 0 := by
    rw [N.massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum]
    intro θ
    refine hscale_lc θ hx_pos hxstar_pos (fun r hr => ?_) (hxstar_lc θ)
    have hv_mem : (fun s => (N.prod r s : ℝ) - N.src r s) ∈ N.stoichiometricSubspace :=
      Submodule.subset_span ⟨r, rfl⟩
    have h0 := hx_orth _ hv_mem
    simp only [dotProduct] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  -- Step 4: combine with uniqueness (`eq_of_pos_steadyState`).
  refine ⟨x, ⟨hx_pos, hx_sub, hx_eq⟩, fun y ⟨hy_pos, hy_sub, hy_eq⟩ => ?_⟩
  have hyx : y - x ∈ N.stoichiometricSubspace := by
    have : y - x = (y - x₀) - (x - x₀) := by abel
    rw [this]
    exact Submodule.sub_mem _ hy_sub hx_sub
  exact eq_of_pos_steadyState N hT hδ hsum hk hy_pos hx_pos hyx hy_eq hx_eq

end WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted
