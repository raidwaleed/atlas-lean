/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Composition series of finite `p`-groups

Source: `v1/Atlas/AlgebraNotes/targets.yaml` (Lecture 34, Subsection: Main Theorem
of Algebra, Proposition: every `p`-group is solvable, with a chain of subgroups
`G = G₀ ⊃ G₁ ⊃ ⋯ ⊃ Gₙ = {1}` such that `Gᵢ₊₁` is normal in `Gᵢ` and
`Gᵢ / Gᵢ₊₁ ≅ ℤ / p`). This target has no Lean code in `v1` (it appears only in
`targets.yaml`); the formalization here is new.

The main result is `IsPGroup.exists_chain_zmod_p_quotients`: a finite `p`-group
of order `p ^ n` has such a chain, of length `n + 1`. The quotient condition is
stated in the equivalent form given by the first isomorphism theorem: there is
a surjective homomorphism `Gᵢ →* Multiplicative (ZMod p)` whose kernel is
exactly `Gᵢ₊₁`, viewed as a subgroup of `Gᵢ`. (Stating the quotient
`Gᵢ ⧸ Gᵢ₊₁ ≃* Multiplicative (ZMod p)` directly would require the normality of
`Gᵢ₊₁` in `Gᵢ` as an instance in the statement itself; the homomorphism form
avoids that.)

The chain is Mathlib's tower of subgroups of orders `p ^ 0, …, p ^ n`
(`Sylow.exists_orderEmbedding`) in reverse order; the normality of each term in
the one before it and the existence of the homomorphisms are proved here. The
solvability claim (`IsPGroup.isSolvable`) is the one-line corollary of Mathlib's
`IsPGroup.isNilpotent` and `Group.IsNilpotent.to_isSolvable`.
-/

@[expose] public section

namespace IsPGroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- **Composition series of finite p-groups.** Let $p$ be a prime and let $G$ be a finite
$p$-group of order $p^n$. Then there are subgroups
$G = H_0 \supseteq H_1 \supseteq \cdots \supseteq H_n = \{1\}$ such that for each $i < n$,
$H_{i+1}$ is a normal subgroup of $H_i$ and there is a surjective homomorphism
$H_i \to \mathbb{Z}/p\mathbb{Z}$ with kernel $H_{i+1}$. By the first isomorphism theorem,
$H_i / H_{i+1} \cong \mathbb{Z}/p\mathbb{Z}$ for each $i < n$. -/
theorem exists_chain_zmod_p_quotients (hG : IsPGroup p G) {n : ℕ}
    (hn : Nat.card G = p ^ n) :
    ∃ H : Fin (n + 1) → Subgroup G,
      H 0 = ⊤ ∧
        H (Fin.last n) = ⊥ ∧
        ∀ i : Fin n,
          H i.succ ≤ H i.castSucc ∧
            ((H i.succ).subgroupOf (H i.castSucc)).Normal ∧
            ∃ φ : ↥(H i.castSucc) →* Multiplicative (ZMod p),
              Function.Surjective φ ∧ φ.ker = (H i.succ).subgroupOf (H i.castSucc) := by
  have hp : p.Prime := Fact.out
  obtain ⟨f, hf⟩ := Sylow.exists_orderEmbedding hp hn.symm.dvd
  refine ⟨fun i => f i.rev, Subgroup.eq_top_of_card_eq _ (by simp [hf, hn]),
    Subgroup.eq_bot_of_card_eq _ (by simp [hf]), fun i => ?_⟩
  beta_reduce
  rw [Fin.rev_succ, Fin.rev_castSucc]
  generalize i.rev = j
  have hle : f j.castSucc ≤ f j.succ := f.monotone j.castSucc_lt_succ.le
  have hindex : ((f j.castSucc).subgroupOf (f j.succ)).index = p := by
    have h := (f j.castSucc).relIndex_mul_card (f j.succ)
    rw [inf_eq_left.mpr hle, hf, hf, Fin.val_succ, Fin.val_castSucc, pow_succ'] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h
  have hH := hG.to_subgroup (f j.succ)
  have : Group.IsNilpotent (f j.succ) := hH.isNilpotent
  have hnorm := Subgroup.NormalizerCondition.normal_of_coatom _
    Group.normalizerCondition_of_isNilpotent (hH.isCoatom_iff_index_eq_prime.mpr hindex)
  let e := mulEquivOfPrimeCardEq (G' := Multiplicative (ZMod p))
    ((Subgroup.index_eq_card _).symm.trans hindex) (by simp)
  exact ⟨hle, hnorm, e.toMonoidHom.comp (QuotientGroup.mk' _),
    e.surjective.comp (QuotientGroup.mk'_surjective _),
    by rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']⟩

/-- **Finite p-groups are solvable.** For every prime $p$, every finite $p$-group is
solvable. -/
theorem isSolvable (hG : IsPGroup p G) : Group.IsSolvable G := by
  have : Group.IsNilpotent G := hG.isNilpotent
  infer_instance

end IsPGroup
