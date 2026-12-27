/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.ParentTree
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Counting marked parent maps

For a fixed original leaf set and list of marks, every occurrence of a vertex as a mark
uses one child slot. Repetition may create additional sinks, but can only increase the
number of binary vertices and therefore the number of slot orderings.
-/

namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

open Function Finset
noncomputable section
variable {I V : Type} {ℓ : ℕ}

/-- The number of occurrences of `v` in `m`, zero for infinitely many occurrences. -/
@[expose] public def visits (m : I → V) (v : V) := Nat.card {i // m i = v}

/-- An injective tuple visits its image once and other vertices not at all. -/
public theorem visits_inj {m : I → V} (hm : Injective m) (v : V) [Decidable (v ∈ Set.range m)] :
    visits m v = if v ∈ Set.range m then 1 else 0 := by
  split
  · next h =>
      obtain ⟨i, rfl⟩ := h
      exact Nat.card_eq_one_iff_exists.mpr ⟨⟨i, rfl⟩, fun j => Subtype.ext (hm j.property)⟩
  · next h => exact Nat.card_eq_zero.mpr (.inl ⟨fun i => h ⟨i.val, i.property⟩⟩)

open scoped Classical in
/-- Original leaves have prescribed degree zero. Elsewhere subtract `visits` from two,
truncating at zero. Infinitely many occurrences count as zero visits. -/
@[expose] public def profile (L : Finset V) (m : I → V) (v : V) :=
  if v ∈ L then 0 else 2 - visits m v

/-- An original set of `ℓ` leaves. -/
public abbrev Leaves (V : Type) (ℓ : ℕ) := {L : Finset V // L.card = ℓ}

/-- Vertices outside the original leaf set. -/
public abbrev Inner (L : Leaves V ℓ) := {v // v ∉ L.val}

/-- The vertices of a tuple of nonleaves, forgetting the membership proof. -/
public abbrev marks {L : Leaves V ℓ} (m : I → Inner L) := fun i => (m i).val

/-- A collision record keeps the original leaves, a noninjective tuple of nonleaves, and
a ranked parent map of the prescribed degrees with exactly one root. -/
public abbrev Collision (V I : Type) (ℓ : ℕ) :=
  Σ L : Leaves V ℓ, Σ m : {m : I → Inner L // ¬ Injective m},
    {p : Trees (profile L.val (marks m.val)) // ∃! r, p.val r = none}

variable [Fintype V] [Fintype I]

/-- A parent map on a finite set has exactly one root if and only if the vertex count
is one plus the sum of its child counts. -/
public theorem root_sum {p : V → Option V} :
    (∃! r, p r = none) ↔ Fintype.card V = (∑ v, degree p v) + 1 := by
  have h := degree_sum p
  rw [← h, add_comm (∑ v, degree p v), Nat.add_right_cancel_iff, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨r, hr, hu⟩ => ⟨⟨r, hr⟩, fun v => Subtype.ext (hu v.val v.property)⟩,
    fun ⟨r, hu⟩ => ⟨r.val, r.property, fun v hv => congrArg Subtype.val (hu ⟨v, hv⟩)⟩⟩

private theorem factorial_product (d : V → ℕ) (hd : ∀ v, d v ≤ 2)
    (hs : Fintype.card V = (∑ v, d v) + 1) :
    ∏ v, (d v).factorial = 2 ^ (Nat.card {v // d v = 0} - 1) := by
  have e (v : V) : d v = 0 ∨ d v = 1 ∨ d v = 2 := by have := hd v; omega
  have count : ∑ v, (d v + (if d v = 0 then 1 else 0)) =
      ∑ v, (1 + (if d v = 2 then 1 else 0 : ℕ)) := by
    exact sum_congr rfl fun v _ => by rcases e v with h | h | h <;> simp [h]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one,
    sum_boole, Nat.cast_id] at count
  have fact (v : V) : (d v).factorial = 2 ^ (if d v = 2 then 1 else 0 : ℕ) := by
    rcases e v with h | h | h <;> simp [h, Nat.factorial_two]
  simp_rw [fact]
  rw [prod_pow_eq_pow_sum, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  omega

private theorem balance (L : Finset V) {m : I → V} (hm : Injective m) (hne : ∀ i, m i ∉ L) :
    (∑ v, profile L m v) + Fintype.card I + 2 * L.card = 2 * Fintype.card V := by
  classical
  have point (v : V) : profile L m v + (if v ∈ Set.range m then 1 else 0) +
      2 * (if v ∈ L then 1 else 0) = 2 := by
    by_cases h : v ∈ L
    · have hv : v ∉ Set.range m := by rintro ⟨i, rfl⟩; exact hne i h
      simp [profile, h, hv]
    · rw [profile, ite_eq_right h, visits_inj hm]
      split <;> simp
  have h := sum_congr (s₁ := univ) rfl (fun v _ => point v)
  have hcard : (univ.filter (· ∈ Set.range m)).card = Fintype.card I := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Set.ncard_range_of_injective hm).trans Nat.card_eq_fintype_card
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_boole, hcard] at h
  simpa [mul_comm] using h

omit [Fintype I] [Fintype V] in
private theorem profile_spec (L : Finset V) {m : I → V} (hm : Injective m) (hne : ∀ i, m i ∉ L)
    (v : V) : (profile L m v = 0 ↔ v ∈ L) ∧ (profile L m v = 1 ↔ v ∈ Set.range m) ∧
      profile L m v ≤ 2 := by
  classical
  by_cases h : v ∈ L
  · have hv : v ∉ Set.range m := by rintro ⟨i, rfl⟩; exact hne i h
    simp [profile, h, hv]
  · rw [profile, ite_eq_right h, visits_inj hm]
    by_cases hv : v ∈ Set.range m <;> simp [h, hv]

/-- If `|V| + 1 = 2ℓ + |I|` for finite `V, I`, each regular code has exactly `ℓ` leaves,
none marked, and its leaves and marks determine every child count by `profile`. -/
public theorem code_shape (c : Code V I) (hn : Fintype.card V + 1 = 2 * ℓ + Fintype.card I) :
    ∃ L : Leaves V ℓ, (∀ i, c.val.1 i ∉ L.val) ∧
      (∀ v, degree c.val.2 v = 0 ↔ v ∈ L.val) ∧
      ∀ v, degree c.val.2 v = profile L.val c.val.1 v := by
  classical
  let L := univ.filter fun v => degree c.val.2 v = 0
  have hl (v : V) : degree c.val.2 v = 0 ↔ v ∈ L := by simp [L]
  have hm (i : I) : c.val.1 i ∉ L := by simp [L, c.property.2.2.2.1]
  have hd (v : V) : degree c.val.2 v = profile L c.val.1 v := by
    by_cases h : v ∈ L
    · simp [profile, h, (hl v).mpr h]
    rw [profile, ite_eq_right h, visits_inj c.property.1]
    split
    · next hv =>
        obtain ⟨i, rfl⟩ := hv
        exact c.property.2.2.2.1 i
    · next hv => exact (c.property.2.2.2.2 v hv).resolve_left (mt (hl v).mp h)
  have he := balance L c.property.1 hm
  simp_rw [← hd] at he
  have := root_sum.mp c.property.2.2.1
  exact ⟨⟨L, by omega⟩, hm, hl, hd⟩

private abbrev RegularData (V I : Type) (ℓ : ℕ) :=
  Σ L : Leaves V ℓ, Σ m : I ↪ Inner L, Trees (profile L.val (marks m))

private theorem regular_sum (hn : Fintype.card V + 1 = 2 * ℓ + Fintype.card I)
    (L : Leaves V ℓ) (m : I ↪ Inner L) :
    Fintype.card V = (∑ v, profile L.val (marks m) v) + 1 := by
  have h := balance L.val (m := marks m) (Subtype.val_injective.comp m.injective)
    (fun i => (m i).property)
  rw [L.property] at h
  omega

private def regularEquiv (hn : Fintype.card V + 1 = 2 * ℓ + Fintype.card I) :
    RegularData V I ℓ ≃ Code V I := by
  let F : RegularData V I ℓ → Code V I := by
    rintro ⟨L, m, p⟩
    have spec (v : V) := profile_spec L.val (m := marks m) (Subtype.val_injective.comp m.injective)
      (fun i => (m i).property) v
    refine ⟨(marks m, p.val), Subtype.val_injective.comp m.injective, p.property.1,
      root_sum.mpr ?_, ?_, ?_⟩
    · simp_rw [p.property.2]
      exact regular_sum hn L m
    · intro i
      exact (p.property.2 _).trans ((spec _).2.1.mpr ⟨i, rfl⟩)
    · intro v hv
      have h := mt (spec v).2.1.mp hv
      have := (spec v).2.2
      change degree p.val v = 0 ∨ degree p.val v = 2
      rw [p.property.2]
      omega
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨L, m, p⟩ ⟨K, t, q⟩ h
    have hp : p.val = q.val := congrArg (fun c => c.val.2) h
    have hm : marks m = marks t := congrArg (fun c => c.val.1) h
    have hL : L = K := by
      refine Subtype.ext (Finset.ext fun v => ?_)
      rw [← (profile_spec _ (m := marks m) (Subtype.val_injective.comp m.injective)
        (fun i => (m i).property) v).1, ← p.property.2, hp, q.property.2]
      exact (profile_spec _ (m := marks t) (Subtype.val_injective.comp t.injective)
        (fun i => (t i).property) v).1
    subst K
    have em : m = t := Embedding.ext fun i => Subtype.ext (congrFun hm i)
    subst t
    rw [show p = q from Subtype.ext hp]
  · intro c
    obtain ⟨L, hL, -, hd⟩ := code_shape c hn
    let m : I ↪ Inner L := ⟨fun i => ⟨c.val.1 i, hL i⟩,
      fun _ _ h => c.property.1 (congrArg Subtype.val h)⟩
    exact ⟨⟨L, m, c.val.2, c.property.2.1, hd⟩, rfl⟩

private theorem card_regular_fiber (hn : Fintype.card V + 1 = 2 * ℓ + Fintype.card I)
    (L : Leaves V ℓ) (m : I ↪ Inner L) :
    Nat.card (Trees (profile L.val (marks m))) * 2 ^ (ℓ - 1) = (Fintype.card V - 1).factorial := by
  have hs := regular_sum hn L m
  have spec (v : V) := profile_spec L.val (m := marks m) (Subtype.val_injective.comp m.injective)
    (fun i => (m i).property) v
  have he : Nat.card {v // profile L.val (marks m) v = 0} = ℓ := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun v => (spec v).1)]
    exact (Nat.card_coe_set_eq (↑L.val : Set V)).trans ((Set.ncard_coe_finset _).trans L.property)
  have h := card_trees _ hs
  rwa [factorial_product _ (fun v => (spec v).2.2) hs, he] at h

omit [Fintype I] in
private theorem card_collision_fiber (L : Leaves V ℓ) (m : I → Inner L) :
    Nat.card {p : Trees (profile L.val (marks m)) // ∃! r, p.val r = none} * 2 ^ (ℓ - 1) ≤
      (Fintype.card V - 1).factorial := by
  classical
  let d := profile L.val (marks m)
  let A := {p : Trees d // ∃! r, p.val r = none}
  by_cases ha : Nonempty A
  · obtain ⟨p, hp⟩ := ha
    have hs := root_sum.mp hp
    simp_rw [p.property.2] at hs
    have hd (v : V) : d v ≤ 2 := by unfold d profile; split <;> omega
    have hz : ℓ ≤ Nat.card {v // d v = 0} := by
      rw [← L.property, Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, by simp [d, profile, hv]⟩
    rw [← card_trees _ hs, factorial_product _ hd hs]
    apply Nat.mul_le_mul (Nat.card_le_card_of_injective (Subtype.val : A → Trees d)
      Subtype.val_injective)
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hz _)
  · have h : Nat.card A = 0 := Nat.card_eq_zero.mpr (.inl (not_nonempty_iff.mp ha))
    change Nat.card A * _ ≤ _
    rw [h, zero_mul]
    exact Nat.zero_le _

private theorem card_inner (L : Leaves V ℓ) [Fintype (Inner L)] :
    Fintype.card (Inner L) = Fintype.card V - ℓ := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_coe, L.property]

/-- For `n + 1 = 2ℓ + r`, counting regular codes on `n` labels with `r` mark positions
and ordering the children gives the product of the leaf, mark, and slot counts. -/
public theorem card_codes (hn : Fintype.card V + 1 = 2 * ℓ + Fintype.card I) :
    Nat.card (Code V I) * 2 ^ (ℓ - 1) = (Fintype.card V).choose ℓ *
      (Fintype.card V - ℓ).descFactorial (Fintype.card I) * (Fintype.card V - 1).factorial := by
  classical
  rw [← Nat.card_congr (regularEquiv hn), Nat.card_sigma, sum_mul]
  have h (L : Leaves V ℓ) : Nat.card (Σ m : I ↪ Inner L, Trees (profile L.val (marks m))) *
      2 ^ (ℓ - 1) = (Fintype.card V - ℓ).descFactorial (Fintype.card I) *
        (Fintype.card V - 1).factorial := by
    rw [Nat.card_sigma, sum_mul, sum_const_nat (fun m _ => card_regular_fiber hn L m),
      card_univ, Fintype.card_embedding_eq, card_inner]
  rw [sum_const_nat (fun L _ => h L), card_univ, Fintype.card_finset_len, mul_assoc]

/-- For finite `V, I`, the number of noninjective tuples of nonleaves is the difference
between the function and embedding counts, by `Fintype.card_embedding_eq`. -/
private theorem card_repeated (L : Leaves V ℓ) [Fintype {m : I → Inner L // ¬ Injective m}] :
    Fintype.card {m : I → Inner L // ¬ Injective m} = (Fintype.card V - ℓ) ^ Fintype.card I -
      (Fintype.card V - ℓ).descFactorial (Fintype.card I) := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fun,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding I (Inner L)),
    Fintype.card_embedding_eq, card_inner]

/-- For `n` vertices, `r` mark positions, and `ℓ` original leaves, the collision count
multiplied by `2^(ℓ-1)` is at most `n.choose ℓ` times the number of noninjective `r`-tuples
on `n - ℓ` vertices times `(n - 1)!`. -/
public theorem card_collision_le (V I : Type) [Fintype V] [Fintype I] (ℓ : ℕ) :
    Nat.card (Collision V I ℓ) * 2 ^ (ℓ - 1) ≤ (Fintype.card V).choose ℓ *
      ((Fintype.card V - ℓ) ^ Fintype.card I -
        (Fintype.card V - ℓ).descFactorial (Fintype.card I)) *
      (Fintype.card V - 1).factorial := by
  classical
  rw [Nat.card_sigma, sum_mul, mul_assoc]
  calc
    _ ≤ ∑ L : Leaves V ℓ, ∑ _ : {m : I → Inner L // ¬ Injective m},
        (Fintype.card V - 1).factorial := by
      refine sum_le_sum fun L _ => ?_
      rw [Nat.card_sigma, sum_mul]
      exact sum_le_sum fun m _ => card_collision_fiber L m.val
    _ = _ := by simp only [sum_const, card_univ, card_repeated, Fintype.card_finset_len,
        smul_eq_mul]

end
end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
