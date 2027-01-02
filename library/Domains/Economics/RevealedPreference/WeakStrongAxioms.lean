/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.BudgetExhaustion
public import Domains.Economics.RevealedPreference.GARP

@[expose] public section

/-!
# Weak and strong axioms of revealed preference

For observations at strictly positive prices with nonnegative chosen bundles, WARP rules out
mutual affordability of distinct choices. SARP also rules out a return edge after a chain of
comparisons. Both forbid ties between distinct choices on both budget lines, unlike GARP.

The comparisons use `DemandData` with finitely many goods. They need no sign restrictions
and work for any observation index, from a finite sample to all positive price–income pairs
of a demand function. The utility results use only nonnegative bundles, in contrast to
`DemandData.garp_of_rationalizes`, which assumes maximization over all real bundles.

## References

* [Houthakker (1950), Revealed preference and the utility function,
  Economica 17](https://doi.org/10.2307/2549382) (not read; unverified)
* [Ville (1951), The existence-conditions of a total utility function,
  Review of Economic Studies 19](https://doi.org/10.2307/2295741) (not read; unverified)
* [Varian (1982), The nonparametric approach to demand analysis,
  Econometrica 50](https://doi.org/10.2307/1912771) (not read; unverified)
-/

namespace MathlibExt.Economics.RevealedPreference.DemandData

open SecondWelfareTheorem (consumptionSet)

variable {ι G : Type*}

/-- All observations of a demand function with nonnegative values, indexed by strictly positive
price vectors and positive incomes. Applying `weakAxiom` or `strongAxiom` to these data tests the
corresponding axiom for the function. The comparison budget is observed expenditure, not income. -/
def ofDemandFunction
    (x : {p : G → ℝ // ∀ g, 0 < p g} → {m : ℝ // 0 < m} → consumptionSet G) :
    DemandData ({p : G → ℝ // ∀ g, 0 < p g} × {m : ℝ // 0 < m}) G where
  price t := t.1.val
  bundle t := (x t.1 t.2).val

variable [Fintype G] (D : DemandData ι G)

/-- Direct revealed preference over an arbitrary bundle `y`: at observation `i` it costs
at most as much as the chosen bundle. -/
def affordable (i : ι) (y : G → ℝ) : Prop :=
  D.price i ⬝ᵥ y ≤ D.price i ⬝ᵥ D.bundle i

/-- Strict direct revealed preference over an arbitrary bundle `y`: at observation `i` it costs
less than the chosen bundle. -/
def strictlyAffordable (i : ι) (y : G → ℝ) : Prop :=
  D.price i ⬝ᵥ y < D.price i ⬝ᵥ D.bundle i

/-- On observed bundles, affordability is `DirectlyRevealedPreferred`. -/
@[simp] theorem affordable_bundle_iff (i j : ι) :
    D.affordable i (D.bundle j) ↔ D.DirectlyRevealedPreferred i j := Iff.rfl

/-- On observed bundles, strict affordability is `StrictlyDirectlyRevealedPreferred`. -/
@[simp] theorem strictlyAffordable_bundle_iff (i j : ι) :
    D.strictlyAffordable i (D.bundle j) ↔ D.StrictlyDirectlyRevealedPreferred i j := Iff.rfl

/-- **Weak axiom of revealed preference (WARP).** If two chosen bundles differ and the first
is directly revealed preferred to the second, the second is not directly revealed preferred
to the first. Different observations of the same bundle impose no restriction. -/
def weakAxiom : Prop :=
  ∀ i j, D.bundle i ≠ D.bundle j → D.DirectlyRevealedPreferred i j →
    ¬ D.DirectlyRevealedPreferred j i

/-- **Strong axiom of revealed preference (SARP).** If two chosen bundles differ and a chain
of direct comparisons leads from the first to the second, even a weak direct comparison
from the second back to the first is forbidden. -/
def strongAxiom : Prop :=
  ∀ i j, D.bundle i ≠ D.bundle j → D.RevealedPreferred i j →
    ¬ D.DirectlyRevealedPreferred j i

/-- By `not_lt`, GARP says that if `i` is revealed preferred to `j`, the bundle at `i` costs
at least as much as the bundle at `j` at the prices of `j`. -/
theorem garp_iff_forall_dotProduct_le :
    D.GARP ↔ ∀ i j, D.RevealedPreferred i j →
      D.price j ⬝ᵥ D.bundle j ≤ D.price j ⬝ᵥ D.bundle i := by
  simp only [GARP, StrictlyDirectlyRevealedPreferred, not_lt]

variable {D}

/-- SARP implies WARP, using `Relation.TransGen.single` for the forward comparison. -/
theorem strongAxiom.weakAxiom (h : D.strongAxiom) : D.weakAxiom :=
  fun i j hne hij => h i j hne (Relation.TransGen.single hij)

/-- SARP implies GARP even if several observations choose the same bundle. -/
theorem strongAxiom.garp (h : D.strongAxiom) : D.GARP := by
  intro i j hij hji
  by_cases he : D.bundle i = D.bundle j
  · unfold StrictlyDirectlyRevealedPreferred at hji
    rw [he] at hji
    exact lt_irrefl _ hji
  · exact h i j he hij (le_of_lt hji)

variable {u : (G → ℝ) → ℝ} {w : ι → ℝ} {i j : ι}
  (hD : ∀ k, Consumer.IsMarshallianDemand u (consumptionSet G) (D.price k) (w k) (D.bundle k))

include hD

/-- If each observed bundle maximizes the same utility on its nonnegative budget set at
income `w k`, revealed preference implies weakly higher utility. -/
theorem utility_le_of_revealedPreferred (hij : D.RevealedPreferred i j) :
    u (D.bundle j) ≤ u (D.bundle i) := by
  refine Relation.TransGen.closed' (P := fun k => u (D.bundle j) ≤ u (D.bundle k)) ?_ hij le_rfl
  intro a b hab hle
  exact hle.trans ((hD a).2 _ ⟨(hD b).1.1, le_trans hab (hD a).1.2⟩)

private theorem isMarshallianDemand_of_utility_le (hij : D.DirectlyRevealedPreferred i j)
    (hle : u (D.bundle i) ≤ u (D.bundle j)) :
    Consumer.IsMarshallianDemand u (consumptionSet G) (D.price i) (w i) (D.bundle j) :=
  ⟨⟨(hD j).1.1, le_trans hij (hD i).1.2⟩, fun y hy => ((hD i).2 y hy).trans hle⟩

/-- If each choice uniquely maximizes the same utility on its nonnegative budget set at
income `w k`, direct revealed preference between distinct choices implies strictly higher
utility, even when the two bundles cost the same at the first observation. -/
theorem utility_lt_of_directlyRevealedPreferred
    (huniq : ∀ k y, Consumer.IsMarshallianDemand u (consumptionSet G) (D.price k) (w k) y →
      y = D.bundle k) (hne : D.bundle i ≠ D.bundle j) (hij : D.DirectlyRevealedPreferred i j) :
    u (D.bundle j) < u (D.bundle i) :=
  lt_of_not_ge fun hle => hne.symm (huniq i _ (isMarshallianDemand_of_utility_le hD hij hle))

/-- If each choice uniquely maximizes the same utility on its nonnegative budget set at
income `w k`, the data satisfy SARP. -/
theorem strongAxiom_of_unique_maximizers
    (huniq : ∀ k y, Consumer.IsMarshallianDemand u (consumptionSet G) (D.price k) (w k) y →
      y = D.bundle k) : D.strongAxiom := by
  intro i j hne hij hji
  exact not_le_of_gt (utility_lt_of_directlyRevealedPreferred hD huniq hne.symm hji)
    (utility_le_of_revealedPreferred hD hij)

/-- If each choice maximizes the same locally nonsatiated utility on its nonnegative budget
set at income `w k`, the data satisfy GARP. Local nonsatiation is relative to the nonnegative
orthant, and maximizers need not be unique. -/
theorem garp_of_isMarshallianDemand (hu : Consumer.LocallyNonsatiated u (consumptionSet G)) :
    D.GARP := by
  intro i j hij hji
  have hrev : D.DirectlyRevealedPreferred j i := le_of_lt hji
  have hmax := isMarshallianDemand_of_utility_le hD hrev (utility_le_of_revealedPreferred hD hij)
  exact ne_of_lt (lt_of_lt_of_le hji (hD j).1.2)
    (Consumer.dotProduct_eq_of_isMarshallianDemand hu hmax)

omit hD

/-- **Revealed preference for a finite sample.** With finitely many observations, a nonempty
finite set of goods, strictly positive prices and nonnegative choices, SARP implies WARP and
GARP. For any utility maximized by every choice among nonnegative bundles costing at most its
observed expenditure, uniqueness implies SARP and WARP, and local nonsatiation on the orthant
implies GARP even without uniqueness.

Finiteness of the sample, nonemptiness of the goods and price positivity specify the economic
setting. The general implications `strongAxiom.weakAxiom`, `strongAxiom.garp`,
`strongAxiom_of_unique_maximizers` and `garp_of_isMarshallianDemand` do not require them. -/
theorem finiteSample_axioms [_hι : Finite ι] [_hG : Nonempty G] (D : DemandData ι G)
    (_hp : ∀ k g, 0 < D.price k g) (hx : ∀ k, D.bundle k ∈ consumptionSet G) :
    (D.strongAxiom → D.weakAxiom ∧ D.GARP) ∧
      ∀ u : (G → ℝ) → ℝ,
        (∀ k y, y ∈ consumptionSet G → D.affordable k y → u y ≤ u (D.bundle k)) →
        ((∀ k y, y ∈ consumptionSet G → D.affordable k y → u (D.bundle k) ≤ u y →
          y = D.bundle k) → D.strongAxiom ∧ D.weakAxiom) ∧
        (Consumer.LocallyNonsatiated u (consumptionSet G) → D.GARP) := by
  refine ⟨fun hs => ⟨hs.weakAxiom, hs.garp⟩, ?_⟩
  intro u hmax
  have hd (k : ι) : Consumer.IsMarshallianDemand u (consumptionSet G) (D.price k)
      (D.price k ⬝ᵥ D.bundle k) (D.bundle k) :=
    ⟨⟨hx k, le_rfl⟩, fun y hy => hmax k y hy.1 hy.2⟩
  refine ⟨fun huniq => ?_, garp_of_isMarshallianDemand hd⟩
  have hs := strongAxiom_of_unique_maximizers hd fun k y hy =>
    huniq k y hy.1.1 hy.1.2 (hy.2 _ (hd k).1)
  exact ⟨hs, hs.weakAxiom⟩

end MathlibExt.Economics.RevealedPreference.DemandData
