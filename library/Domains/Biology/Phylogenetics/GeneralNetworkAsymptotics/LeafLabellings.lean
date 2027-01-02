/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.Exceptional
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finite.Perm
import Mathlib.Algebra.BigOperators.Fin

/-!
# Leaf labellings and vertex permutations

For a valid matrix, an automorphism fixing the leaf labels is determined by its restriction
to the parents of reticulations. If the matrix is also tree-child, the labels alone suffice.
We compare the sizes of the orbits, retaining the quotient by the given isomorphism
relation throughout.
-/

namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
open WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted Function Finset Relation MulAction
noncomputable section

variable {n k ℓ : ℕ} {M N : NetworkMatrix n} {σ : Equiv.Perm (Fin n)}

private def Carries (σ : Equiv.Perm (Fin n)) (M N : NetworkMatrix n) : Prop :=
  ∀ u v, N (σ u) (σ v) = M u v

private theorem Carries.col (e : Carries σ M N) (v : Fin n) :
    col N (σ v) = col M v := by
  symm
  exact Fintype.sum_equiv σ _ _ fun u => congrArg Fin.val (e u v).symm

private theorem Carries.row (e : Carries σ M N) (v : Fin n) :
    row N (σ v) = row M v := by
  symm
  exact Fintype.sum_equiv σ _ _ fun w => congrArg Fin.val (e v w).symm

private theorem Carries.valid (e : Carries σ M N) (h : Valid k M) : Valid k N := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    have back (a b : Fin n) (he : N a b ≠ 0) : M (σ.symm a) (σ.symm b) ≠ 0 := by
      rwa [← e, σ.apply_symm_apply, σ.apply_symm_apply]
    exact h.acyclic (σ.symm v) (TransGen.lift σ.symm (r := fun a b => N a b ≠ 0)
      (p := fun a b => M a b ≠ 0) back _ _ hv)
  · obtain ⟨r, hr, hu⟩ := h.root
    refine ⟨σ r, (e.col r).trans hr, fun v hv => ?_⟩
    obtain ⟨v, rfl⟩ := σ.surjective v
    exact congrArg σ (hu v ((e.col v).symm.trans hv))
  · intro v
    obtain ⟨v, rfl⟩ := σ.surjective v
    rw [e.col, e.row]
    exact h.shape v
  · refine Eq.trans (Nat.card_congr (α := Heads N) (β := Heads M) ?_) h.heads
    exact (Equiv.subtypeEquiv σ fun v => by rw [e.col]).symm

private theorem Carries.tree (e : Carries σ M N) (h : TreeChild M) : TreeChild N := by
  rintro v ⟨u, hu⟩
  obtain ⟨v, rfl⟩ := σ.surjective v
  obtain ⟨u, rfl⟩ := σ.surjective u
  rw [e] at hu
  obtain ⟨w, hw, hc⟩ := h v ⟨u, hu⟩
  exact ⟨σ w, by rwa [e], (e.col w).trans hc⟩

private def exposedParent (M : NetworkMatrix n) (v : Fin n) : Prop :=
  ∃ w, M v w ≠ 0 ∧ col M w = 2

private theorem card_parents (h : Valid k M) : Nat.card {v // exposedParent M v} ≤ 2 * k := by
  classical
  let F := fun x : Σ b : Heads M, Parents M b.val =>
    (⟨x.2.val, x.1.val, x.2.property, x.1.property⟩ : {v // exposedParent M v})
  have hs : Surjective F := by
    rintro ⟨v, w, hv, hw⟩
    exact ⟨⟨⟨w, hw⟩, v, hv⟩, rfl⟩
  refine (Nat.card_le_card_of_surjective F hs).trans ?_
  rw [Nat.card_sigma, ← h.heads, Nat.card_eq_fintype_card, mul_comm]
  calc
    _ ≤ ∑ _ : Heads M, 2 := by
      refine sum_le_sum fun b _ => ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
      refine le_trans ?_ b.property.le
      exact sum_le_sum fun u _ => by split <;> omega
    _ = _ := by simp

private theorem preserve (e : Carries σ M M) (v : Fin n) :
    exposedParent M (σ v) ↔ exposedParent M v := by
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨w, rfl⟩ := σ.surjective w
    exact ⟨w, by rwa [e] at hw, (e.col w).symm.trans hc⟩
  · rintro ⟨w, hw, hc⟩
    exact ⟨σ w, by rwa [e], (e.col w).trans hc⟩

private theorem rigid {τ : Equiv.Perm (Fin n)} {l : Fin ℓ → Fin n} (h : Valid k M)
    (hl : Labels M l) (hs : Carries σ M M) (ht : Carries τ M M)
    (hf : ∀ i, σ (l i) = τ (l i))
    (hp : TreeChild M ∨ ∀ v, exposedParent M v → σ v = τ v) : σ = τ := by
  let G : Digraph (Fin n) := ⟨fun u v => M v u ≠ 0⟩
  have hd : G.IsAcyclic := fun v hv => h.acyclic v (transGen_swap.mp hv)
  refine Equiv.ext fun v => ?_
  induction v using (Digraph.isAcyclic_iff_wellFounded.mp hd).induction with
  | h v ih =>
    by_cases hv : row M v = 0
    · obtain ⟨i, rfl⟩ := (hl.2 v).mpr hv
      exact hf i
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w, (M v w).val ≠ 0 from hv)
    have child (b : Fin n) (hb : M v b ≠ 0) (hc : col M b = 1) : σ v = τ v := by
      apply parent_unique ((hs.col b).trans hc)
      · rwa [hs]
      · rw [ih b hb, ht]
        exact hb
    rcases hp with htc | hfix
    · obtain ⟨b, hb, hc⟩ := htc v ⟨w, Fin.val_ne_zero_iff.mp hw⟩
      exact child b hb hc
    · by_cases hc : col M w = 2
      · exact hfix v ⟨w, Fin.val_ne_zero_iff.mp hw, hc⟩
      have := le_col M v w
      have := h.shape w
      exact child w (Fin.val_ne_zero_iff.mp hw) (by omega)

private abbrev size (k ℓ : ℕ) := 2 * ℓ + 2 * k - 1
private abbrev Perms (k ℓ : ℕ) := Equiv.Perm (Fin (size k ℓ))
private abbrev Classes (k ℓ : ℕ) (P : NetworkMatrix (size k ℓ) → Prop) :=
  Quot (leafIso (k := k) (ℓ := ℓ) (P := P))

variable {P : NetworkMatrix (size k ℓ) → Prop}

private theorem iso_equiv : Equivalence (leafIso (k := k) (ℓ := ℓ) (P := P)) := by
  refine ⟨fun _ => ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · rintro x y ⟨σ, he, hl⟩
    exact ⟨σ.symm, fun u v => by simpa using (he (σ.symm u) (σ.symm v)).symm,
      fun i => σ.symm_apply_eq.mpr (hl i).symm⟩
  · rintro x y z ⟨σ, he, hl⟩ ⟨τ, hf, hm⟩
    exact ⟨σ.trans τ, fun u v => (hf _ _).trans (he u v),
      fun i => (congrArg τ (hl i)).trans (hm i)⟩

private theorem card_models (k ℓ : ℕ) (P : NetworkMatrix (size k ℓ) → Prop) :
    Nat.card (LeafModels k ℓ P) = vertexCount k (size k ℓ) P * ℓ.factorial := by
  classical
  let A := Matrices k (size k ℓ) P
  let F : (Σ x : A, Fin ℓ ≃ Sinks x.val) → LeafModels k ℓ P := by
    rintro ⟨x, e⟩
    refine ⟨(x.val, fun i => (e i).val), realizes_iff.mpr ⟨x.property.1,
      Subtype.val_injective.comp e.injective, ?_⟩, x.property.2⟩
    intro v
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hf : Bijective F := by
    constructor
    · rintro ⟨x, e⟩ ⟨y, f⟩ h
      have hx : x = y := Subtype.ext (congrArg (fun z => z.val.1) h)
      subst y
      have he : e = f := Equiv.ext fun i => Subtype.ext (congrArg (fun z => z.val.2 i) h)
      rw [he]
    · rintro ⟨⟨M, l⟩, h, hP⟩
      obtain ⟨hv, hi, hr⟩ := realizes_iff.mp h
      let e : Fin ℓ ≃ Sinks M := by
        refine Equiv.ofBijective (fun i => ⟨l i, (hr _).mp ⟨i, rfl⟩⟩) ⟨?_, ?_⟩
        · exact fun _ _ he => hi (congrArg Subtype.val he)
        · intro v
          obtain ⟨i, he⟩ := (hr _).mpr v.property
          exact ⟨i, Subtype.ext he⟩
      exact ⟨⟨⟨M, hv, hP⟩, e⟩, rfl⟩
  have each (x : A) : Nat.card (Fin ℓ ≃ Sinks x.val) = ℓ.factorial := by
    have hs := x.property.1.size
    rw [Nat.card_eq_fintype_card] at hs
    unfold size at hs
    have he : Fintype.card (Sinks x.val) = ℓ := by omega
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq he).symm,
      Fintype.card_fin]
  rw [← Nat.card_congr (Equiv.ofBijective F hf), Nat.card_sigma,
    sum_const_nat (fun x _ => each x), card_univ, vertex_eq, Nat.card_eq_fintype_card]

private def Invariant (k ℓ : ℕ) (P : NetworkMatrix (size k ℓ) → Prop) :=
  ∀ {M N : NetworkMatrix (size k ℓ)} {σ}, Carries σ M N → Valid k M → P M → P N

private def rename (hp : Invariant k ℓ P) (σ : Perms k ℓ) (x : LeafModels k ℓ P) :
    LeafModels k ℓ P := by
  let N := fun u v => x.val.1 (σ.symm u) (σ.symm v)
  have e : Carries σ x.val.1 N := fun u v => by simp [N]
  obtain ⟨hv, hi, hl⟩ := realizes_iff.mp x.property.1
  refine ⟨(N, σ ∘ x.val.2), realizes_iff.mpr ⟨e.valid hv, σ.injective.comp hi, ?_⟩,
    hp e hv x.property.2⟩
  intro v
  obtain ⟨w, rfl⟩ := σ.surjective v
  rw [e.row, ← hl]
  exact ⟨fun ⟨i, he⟩ => ⟨i, σ.injective he⟩, fun ⟨i, he⟩ => ⟨i, congrArg σ he⟩⟩

@[instance_reducible]
private def action (hp : Invariant k ℓ P) : MulAction (Perms k ℓ) (LeafModels k ℓ P) where
  smul := rename hp
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

private theorem orbit_eq (hp : Invariant k ℓ P) (x : LeafModels k ℓ P) :
    let _ := action hp
    {y | Quot.mk leafIso y = Quot.mk leafIso x} = orbit (Perms k ℓ) x := by
  let _ := action hp
  ext y
  rw [Set.mem_ofPred_eq, eq_comm, iso_equiv.quot_mk_eq_iff, mem_orbit_iff]
  constructor
  · rintro ⟨σ, he, hl⟩
    refine ⟨σ, Subtype.ext (Prod.ext (funext fun u => funext fun v => ?_) (funext hl))⟩
    change x.val.1 (σ.symm u) (σ.symm v) = y.val.1 u v
    simpa using (he (σ.symm u) (σ.symm v)).symm
  · rintro ⟨σ, rfl⟩
    refine ⟨σ, fun u v => ?_, fun _ => rfl⟩
    change x.val.1 (σ.symm (σ u)) (σ.symm (σ v)) = _
    rw [σ.symm_apply_apply, σ.symm_apply_apply]

private theorem stab_bound (hp : Invariant k ℓ P) {C : ℕ} (hc : 1 ≤ C)
    (x : LeafModels k ℓ P) (ha : TreeChild x.val.1 ∨ (2 * k).factorial ≤ C) :
    let _ := action hp
    Nat.card (stabilizer (Perms k ℓ) x) ≤ C := by
  let _ := action hp
  let A := stabilizer (Perms k ℓ) x
  have auto (s : A) : Carries s.val x.val.1 x.val.1 := by
    have he : rename hp s.val x = x := mem_stabilizer_iff.mp s.property
    intro u v
    have h := congrArg (fun y => y.val.1 (s.val u) (s.val v)) he.symm
    simpa [rename] using h
  have fix (s : A) (i : Fin ℓ) : s.val (x.val.2 i) = x.val.2 i := by
    have he : rename hp s.val x = x := mem_stabilizer_iff.mp s.property
    exact congrArg (fun y => y.val.2 i) he
  obtain ⟨hv, hl⟩ := realizes_iff.mp x.property.1
  rcases ha with ht | hb
  · have hs : Subsingleton A := ⟨fun s t => Subtype.ext (rigid hv hl (auto s) (auto t)
      (fun i => (fix s i).trans (fix t i).symm) (.inl ht))⟩
    exact (Nat.card_unique (α := A)).le.trans hc
  let F := fun s : A => s.val.subtypePerm (preserve (auto s))
  have hf : Injective F := by
    intro s t he
    refine Subtype.ext (rigid hv hl (auto s) (auto t)
      (fun i => (fix s i).trans (fix t i).symm) (.inr ?_))
    intro v h
    exact congrArg (fun g => (g ⟨v, h⟩).val) he
  have h := Nat.card_le_card_of_injective F hf
  rw [Nat.card_perm] at h
  exact h.trans ((Nat.factorial_le (card_parents hv)).trans hb)

private theorem orbit_bounds (hp : Invariant k ℓ P) {C : ℕ} (hc : 1 ≤ C)
    (ha : ∀ M, P M → TreeChild M ∨ (2 * k).factorial ≤ C) (q : Classes k ℓ P) :
    let A := {y : LeafModels k ℓ P // Quot.mk leafIso y = q}
    Nat.card A ≤ (size k ℓ).factorial ∧ (size k ℓ).factorial ≤ Nat.card A * C := by
  let _ := action hp
  let x := q.out
  have he := Nat.card_congr (orbitProdStabilizerEquivGroup (Perms k ℓ) x)
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin] at he
  have ho := orbit_eq hp x
  change {y | Quot.mk leafIso y = Quot.mk leafIso q.out} = orbit (Perms k ℓ) x at ho
  rw [Quot.out_eq] at ho
  have hcard := congrArg (fun s : Set (LeafModels k ℓ P) => Nat.card s) ho
  intro A
  change Nat.card A = _ at hcard
  rw [hcard, ← he]
  exact ⟨Nat.le_mul_of_pos_right _ Nat.card_pos,
    Nat.mul_le_mul_left _ (stab_bound hp hc x (ha _ x.property.2))⟩

private theorem bounds (hp : Invariant k ℓ P) {C : ℕ} (hc : 1 ≤ C)
    (ha : ∀ M, P M → TreeChild M ∨ (2 * k).factorial ≤ C) :
    vertexCount k (size k ℓ) P * ℓ.factorial ≤ leafCount k ℓ P * (size k ℓ).factorial ∧
      leafCount k ℓ P * (size k ℓ).factorial ≤ vertexCount k (size k ℓ) P * ℓ.factorial * C := by
  classical
  let _ := Fintype.ofFinite (Classes k ℓ P)
  rw [← card_models k, ← Nat.card_congr (Equiv.sigmaFiberEquiv
    (Quot.mk (leafIso (k := k) (ℓ := ℓ) (P := P)))), Nat.card_sigma]
  have he : leafCount k ℓ P * (size k ℓ).factorial = ∑ _ : Classes k ℓ P, (size k ℓ).factorial := by
    rw [sum_const_nat (fun _ _ => rfl), card_univ]
    exact congrArg (· * (size k ℓ).factorial) Nat.card_eq_fintype_card
  rw [he, sum_mul]
  exact ⟨sum_le_sum fun q _ => (orbit_bounds hp hc ha q).1,
    sum_le_sum fun q _ => (orbit_bounds hp hc ha q).2⟩

/-- For `n = 2ℓ + 2k - 1`, the tree-child leaf count times `n!` equals the tree-child
vertex count on `n` labels times `ℓ!`. -/
public theorem leaf_tree (k ℓ : ℕ) :
    leafCount k ℓ TreeChild * (2 * ℓ + 2 * k - 1).factorial =
      vertexCount k (2 * ℓ + 2 * k - 1) TreeChild * ℓ.factorial := by
  have h := bounds (k := k) (ℓ := ℓ) (P := TreeChild) (fun e _ => e.tree) (C := 1) le_rfl
    (fun _ hm => .inl hm)
  rw [mul_one] at h
  exact le_antisymm h.2 h.1

/-- For `n = 2ℓ + 2k - 1`, the number of exceptional leaf classes times `n!` is at most
the exceptional vertex count on `n` labels times `ℓ! (2k)!`. -/
public theorem leaf_exceptional (k ℓ : ℕ) :
    leafCount k ℓ Exceptional * (2 * ℓ + 2 * k - 1).factorial ≤
      vertexCount k (2 * ℓ + 2 * k - 1) Exceptional * ℓ.factorial * (2 * k).factorial := by
  refine (bounds (k := k) (ℓ := ℓ) (P := Exceptional) ?_ (Nat.factorial_pos _)
    (fun _ _ => .inr le_rfl)).2
  intro M N σ e hm h
  have er : Carries σ.symm N M := fun u v => by simpa using (e (σ.symm u) (σ.symm v)).symm
  exact (exceptional_iff (e.valid hm)).mpr fun ht => (exceptional_iff hm).mp h (er.tree ht)

/-- The leaf-labelled count splits into tree-child and exceptional isomorphism classes. -/
public theorem leaf_split (k ℓ : ℕ) : leafCount k ℓ (fun _ => True) =
    leafCount k ℓ TreeChild + leafCount k ℓ Exceptional := by
  classical
  let all := fun _ : NetworkMatrix (size k ℓ) => True
  let forget (P : NetworkMatrix (size k ℓ) → Prop) (q : Classes k ℓ P) : Classes k ℓ all :=
    Quot.mk leafIso ⟨q.out.val, q.out.property.1, trivial⟩
  have inj (P : NetworkMatrix (size k ℓ) → Prop) : Injective (forget P) := by
    intro a b he
    have e := (iso_equiv (P := all) (k := k) (ℓ := ℓ) |>.quot_mk_eq_iff _ _).mp he
    have h : leafIso a.out b.out := e
    exact a.out_eq.symm.trans ((Quot.sound h).trans b.out_eq)
  have disj (a : Classes k ℓ TreeChild) (b : Classes k ℓ Exceptional) :
      forget _ a ≠ forget _ b := by
    intro he
    obtain ⟨σ, hσ, -⟩ := (iso_equiv.quot_mk_eq_iff _ _).mp he
    have e : Carries σ a.out.val.1 b.out.val.1 := hσ
    exact (exceptional_iff (realizes_iff.mp b.out.property.1).1).mp b.out.property.2
      (e.tree a.out.property.2)
  let F := Sum.elim (forget TreeChild) (forget Exceptional)
  have hf : Bijective F := by
    constructor
    · rintro (a | a) (b | b) he
      · exact congrArg Sum.inl (inj _ he)
      · exact (disj a b he).elim
      · exact (disj b a he.symm).elim
      · exact congrArg Sum.inr (inj _ he)
    · intro q
      obtain ⟨x, rfl⟩ := Quot.mk_surjective q
      have lift (P : NetworkMatrix (size k ℓ) → Prop) (hp : P x.val.1) :
          ∃ y : Classes k ℓ P, forget P y = Quot.mk leafIso x := by
        let z : LeafModels k ℓ P := ⟨x.val, x.property.1, hp⟩
        let y := Quot.mk leafIso z
        have e : leafIso y.out z := (iso_equiv.quot_mk_eq_iff _ _).mp y.out_eq
        exact ⟨y, Quot.sound e⟩
      by_cases ht : TreeChild x.val.1
      · obtain ⟨y, hy⟩ := lift TreeChild ht
        exact ⟨.inl y, hy⟩
      · obtain ⟨y, hy⟩ := lift Exceptional (.inl ht)
        exact ⟨.inr y, hy⟩
  unfold leafCount
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.ofBijective F hf).symm

end
end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
