/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SupersolubleTriple.ChiefLine
import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LiftSeries
import Mathlib.Data.Nat.MaxPrimeFac

/-!
# Three abnormal supersoluble factors

We induct on the group order. The pairwise products give a normal Sylow subgroup
for the largest prime. At least two of the three Sylow parts are nontrivial, so the
common action argument gives a cyclic normal subgroup to start the series.

This file makes no claim to be first.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, Problem 19.100 (A. F. Vasil'ev, T. I. Vasil'eva) (not read; unverified).
UnsolvedMath record UM-00701648 (`KOU-19.100`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Supersoluble: a series of normal subgroups with cyclic factors (the encoding of the OpenConjectures
entry `Kourovka17Problem38`). `H` is abnormal when `g ∈ ⟨H, H^g⟩` for all `g` (the conjugation
convention does not matter, since `g` and `g⁻¹` lie in the same subgroups). Factorizations are
equalities of sets.
-/

open scoped Pointwise
open SupersolubleTriple

/-- **Abnormal supersoluble trifactorizations (Kourovka 19.100).** The proposition that for every
finite group $G$ and all subgroups $A$, $B$, $C$ of $G$ that are abnormal in $G$ and supersoluble,
if $G = AB = BC = CA$ as sets, then $G$ is supersoluble. -/
def abnormalSupersolubleTriFactorizationSupersoluble : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A B C : Subgroup G),
    IsAbnormal A → IsAbnormal B → IsAbnormal C →
    IsSupersoluble A → IsSupersoluble B → IsSupersoluble C →
    (A : Set G) * (B : Set G) = Set.univ → (B : Set G) * (C : Set G) = Set.univ →
    (C : Set G) * (A : Set G) = Set.univ → IsSupersoluble G

private theorem cyclic_normal {G : Type} [Group G] [Finite G] [Nontrivial G]
    (hq : ProperQuotients G) {A B C : Subgroup G}
    (hA : IsAbnormal A) (hB : IsAbnormal B) (hC : IsAbnormal C)
    (ha : IsSupersoluble A) (hb : IsSupersoluble B) (hc : IsSupersoluble C)
    (hAB : (A : Set G) * (B : Set G) = Set.univ)
    (hBC : (B : Set G) * (C : Set G) = Set.univ)
    (hCA : (C : Set G) * (A : Set G) = Set.univ) :
    ∃ N : Subgroup G, N.Normal ∧ IsCyclic N ∧ N ≠ ⊥ := by
  let p := (Nat.card G).maxPrimeFac
  have : Fact p.Prime := ⟨Nat.prime_maxPrimeFac_of_one_lt Finite.one_lt_card⟩
  have hm : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p :=
    fun _ => Nat.le_maxPrimeFac Nat.card_pos.ne'
  obtain ⟨P, X, Y, Z, hP, hX, hY, hZ, hXY, hYZ, hZX⟩ :=
    triple_sylow hm ha hb hc hAB hBC hCA
  have hn := P.ne_bot_of_dvd_card Nat.maxPrimeFac_dvd
  have pair {U V : Subgroup G} (he : (U : Set G) * (V : Set G) = (P : Set G))
      (hu : U = ⊥) (hv : V = ⊥) : False := by
    apply hn
    apply SetLike.ext'
    change (P : Set G) = ((⊥ : Subgroup G) : Set G)
    rw [← he, hu, hv, Subgroup.coe_bot, Set.singleton_one, one_mul]
  by_cases hx : X = ⊥
  · exact exists_cyclic_of_pair P hn hq hb hc hB hC hBC hY hZ (pair hXY hx)
      (fun hz => pair hZX hz hx) hYZ
  by_cases hy : Y = ⊥
  · exact exists_cyclic_of_pair P hn hq hc ha hC hA hCA hZ hX (pair hYZ hy) hx hZX
  exact exists_cyclic_of_pair P hn hq ha hb hA hB hAB hX hY hx hy hXY

/-- **Kourovka Problem 19.100, as a statement to prove.**
The statement that for every finite group $G$ and all subgroups $A$, $B$, $C$ of $G$, each abnormal
in $G$ and supersoluble, such that $G = AB = BC = CA$ as sets, $G$ is supersoluble.

(L. S. Kazarin and V. N. Tyutyanov,
2023).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, Problem 19.100 (A. F. Vasil'ev, T. I. Vasil'eva)
(not read; unverified); resolution: L. S. Kazarin and V. N. Tyutyanov, preprint, 2023 (Russian)
(not read; unverified), the Kourovka Notebook (21st issue) marks 19.100 solved
(not read; unverified).
-/
public theorem abnormalSupersolubleTriFactorizationSupersoluble_holds :
    abnormalSupersolubleTriFactorizationSupersoluble := by
  intro G _ _ A B C hA hB hC ha hb hc hAB hBC hCA
  generalize he : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst n
    cases subsingleton_or_nontrivial G with
    | inl _ => exact series_trivial G
    | inr _ =>
      have hq : ProperQuotients G := by
        intro N hN hne
        let f := QuotientGroup.mk' N
        have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
        exact ih _ (quotient_card_lt hne) (G ⧸ N) (A.map f) (B.map f) (C.map f)
          (abnormal_map hA f hf) (abnormal_map hB f hf) (abnormal_map hC f hf)
          (series_image ha _ (f.subgroupMap_surjective A))
          (series_image hb _ (f.subgroupMap_surjective B))
          (series_image hc _ (f.subgroupMap_surjective C))
          (product_map hAB f hf) (product_map hBC f hf) (product_map hCA f hf) rfl
      obtain ⟨N, hN, hcyc, hne⟩ := cyclic_normal hq hA hB hC ha hb hc hAB hBC hCA
      exact HeinekenWitness.Key.lift_series N (hq N hne)

end MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted
