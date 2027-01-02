/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGHomCohomology

/-!
# Cellular approximation in a DG category

A family closed under the chosen shifts, sums and strict cones admits
approximations to objects with small cohomology against the tests. At each
stage one adds generators for the kernel on cohomology. A telescope of
these stages gives the comparison on all shifts of the tests.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints

open _root_.CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology

universe v u₁ u₂ w

variable {R : Type v} [CommRing R]

section Sums

variable {C : Type u₁} [DGCategory R C]

/- `S` is a direct sum of the family `M` up to homotopy, for maps out of it, and maps from the
objects `h r` into it factor through finite partial sums. -/
structure CompactSum {I₀ : Type*} (h : I₀ → C) {ι : Type w} (M : ι → C) (S : C) where
  /- The inclusions. -/
  inj : ∀ i, DGExt R 0 (M i) S
  /- Classes out of `S` are families of classes out of the summands. -/
  bijective : ∀ (z : C) (n : ℤ),
    Function.Bijective (fun (x : DGExt R n S z) (i : ι) => (inj i).comp x (zero_add n))
  /- A class from `h r` to `S` is a finite sum of classes to the summands. -/
  finite : ∀ (r : I₀) (n : ℤ) (x : DGExt R n (h r) S),
    ∃ (s : Finset ι) (y : ∀ i, DGExt R n (h r) (M i)),
      x = ∑ i ∈ s, (y i).comp (inj i) (add_zero n)

/- `T` is a shift of `M`: there is an invertible class of degree `n` from `T` to `M`, whose
inverse has degree `n'`. -/
structure DGShift (M T : C) (n n' : ℤ) (hn : n + n' = 0) where
  /- The class of degree `n`. -/
  hom : DGExt R n T M
  /- Its inverse. -/
  inv : DGExt R n' M T
  /- The class `hom` followed by `inv` is the identity of `T`. -/
  hom_inv : hom.comp inv hn = DGExt.id R T
  /- The class `inv` followed by `hom` is the identity of `M`. -/
  inv_hom : inv.comp hom (by omega) = DGExt.id R M

namespace DGShift

variable {M T : C} {n n' : ℤ} {hn : n + n' = 0} (S : DGShift (R := R) M T n n' hn)

/- The inverse of a shift. -/
private def symm : DGShift (R := R) T M n' n (by omega) := ⟨S.inv, S.hom, S.inv_hom, S.hom_inv⟩

private theorem bijective_hom_comp (z : C) {k m : ℤ} (h : n + k = m) :
    Function.Bijective (fun x : DGExt R k M z => S.hom.comp x h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => S.inv.comp y (by omega), fun x => ?_,
    fun y => ?_⟩
  · change S.inv.comp (S.hom.comp x h) _ = x
    rw [← DGExt.comp_assoc S.inv S.hom x (show n' + n = 0 by omega) h (by omega), S.inv_hom,
      DGExt.id_comp]
  · change S.hom.comp (S.inv.comp y _) _ = y
    rw [← DGExt.comp_assoc S.hom S.inv y hn (by omega) (by omega), S.hom_inv, DGExt.id_comp]

/- Composition with the class `S.hom` of a shift is bijective. -/
theorem bijective_comp_hom (z : C) {k m : ℤ} (h : k + n = m) :
    Function.Bijective (fun x : DGExt R k z T => x.comp S.hom h) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => y.comp S.inv (by omega), fun x => ?_,
    fun y => ?_⟩
  · change (x.comp S.hom h).comp S.inv _ = x
    rw [DGExt.comp_assoc x S.hom S.inv h hn (by omega), S.hom_inv, DGExt.comp_id]
  · change (y.comp S.inv _).comp S.hom _ = y
    rw [DGExt.comp_assoc y S.inv S.hom (by omega) (show n' + n = 0 by omega) (by omega), S.inv_hom,
      DGExt.comp_id]

end DGShift

end Sums

section Approximation

variable {M : Type u₂} [DGCategory R M] {I₀ : Type w} (h : I₀ → M) (G : M → Prop)

/- A class of objects containing all shifts of the `h r`, and closed under small direct sums and
strict cones. -/
structure CellularClosed : Prop where
  /- The class contains the shifts of the `h r`. -/
  shift : ∀ (r : I₀) (n : ℤ), ∃ T : M, G T ∧ Nonempty (DGShift (R := R) (h r) T (-n) n (by omega))
  /- The class contains compact sums of its members. -/
  sum : ∀ {ι : Type w} (N : ι → M), (∀ i, G (N i)) →
    ∃ S : M, G S ∧ Nonempty (CompactSum (R := R) h N S)
  /- The class contains a cone of each closed map between its members. -/
  cone : ∀ {N₁ N₂ : M} (f : DGHom R 0 N₁ N₂), dgDifferential R 0 f = 0 → G N₁ → G N₂ →
    ∃ N₃ : M, G N₃ ∧ Nonempty (DGCone f N₃)
  /- The classes from the `h r` to members of `G` are small. -/
  small : ∀ (N : M), G N → ∀ (r : I₀) (n : ℤ), Small.{w} (DGExt R n (h r) N)

variable {h G}

/- A free cover: a family of classes `x j` into `N` is the restriction of one class out of a
cellular object `F` along classes `e j`, which detect zero maps out of `F`. -/
private theorem CellularClosed.exists_cover (H : CellularClosed (R := R) h G) {N : M} {J : Type w}
    (r : J → I₀) (k : J → ℤ) (x : ∀ j, DGExt R (k j) (h (r j)) N) :
    ∃ F : M, G F ∧ ∃ (π : DGExt R 0 F N) (e : ∀ j, DGExt R (k j) (h (r j)) F),
      (∀ j, (e j).comp π (add_zero _) = x j) ∧
      ∀ {z : M} {n : ℤ} (y : DGExt R n F z),
        (∀ (j : J) (m : ℤ) (hm : k j + n = m), (e j).comp y hm = 0) → y = 0 := by
  choose T hT S using fun j => H.shift (r j) (k j)
  let S' j := (S j).some
  obtain ⟨F, hF, ⟨K⟩⟩ := H.sum T hT
  obtain ⟨π, hπ⟩ := (K.bijective N 0).2 fun j => (S' j).hom.comp (x j) (by omega)
  replace hπ (j : J) : (K.inj j).comp π (zero_add 0) = (S' j).hom.comp (x j) (by omega) :=
    congrFun hπ j
  refine ⟨F, hF, π, fun j => (S' j).inv.comp (K.inj j) (add_zero _), fun j => ?_, fun y hy => ?_⟩
  · rw [DGExt.comp_assoc _ _ _ (add_zero _) (zero_add 0) (by omega), hπ,
      ← DGExt.comp_assoc _ _ _ (show k j + -k j = 0 by omega) (by omega) (by omega),
      (S' j).inv_hom, DGExt.id_comp]
  · refine (K.bijective _ _).1 (funext fun j => ?_)
    refine ((S' j).symm.bijective_hom_comp _ rfl).1 ?_
    change (S' j).inv.comp ((K.inj j).comp y _) _ = (S' j).inv.comp ((K.inj j).comp 0 _) _
    rw [DGExt.comp_zero, DGExt.comp_zero, ← hy j _ rfl,
      DGExt.comp_assoc _ _ _ (add_zero _) (zero_add _) (by omega)]

/- One step of the approximation: a cellular object over `N` maps to another one over `N` so
that every class of maps out of an `h r` which vanishes in `N` is killed. -/
private theorem CellularClosed.exists_step (H : CellularClosed (R := R) h G) {N X : M} (hX : G X)
    (π : DGExt R 0 X N) :
    ∃ X' : M, G X' ∧ ∃ (π' : DGExt R 0 X' N) (i : DGExt R 0 X X'),
      i.comp π' (add_zero 0) = π ∧ ∀ (r : I₀) (n : ℤ) (x : DGExt R n (h r) X),
        x.comp π (add_zero n) = 0 → x.comp i (add_zero n) = 0 := by
  have := H.small X hX
  let J := Σ (r : I₀) (n : ULift.{w} ℤ), Shrink.{w} (DGExt R n.down (h r) X)
  let J' := {j : J // ((equivShrink _).symm j.2.2).comp π (add_zero _) = 0}
  obtain ⟨F, hF, κ, e, he, hd⟩ := H.exists_cover (N := X) (J := J') (fun j => j.1.1)
    (fun j => j.1.2.1.down) (fun j => (equivShrink _).symm j.1.2.2)
  obtain ⟨t, ht, rfl⟩ := κ.exists_rep
  obtain ⟨X', hX', ⟨K⟩⟩ := H.cone t ht hF hX
  have hcls : K.cls = DGExt.mk t ht := rfl
  have hπ : K.cls.comp π (zero_add 0) = 0 := hd _ fun j m hm => by
    obtain rfl : j.1.2.1.down = m := by omega
    rw [← DGExt.comp_assoc (e j) _ _ (add_zero _) (zero_add 0) (by omega), hcls, he j]
    exact j.2
  obtain ⟨π', hπ'⟩ := K.exists_iota_comp_eq π hπ
  refine ⟨X', hX', π', K.iota, hπ', fun r n x hx => ?_⟩
  let j : J' := ⟨⟨r, ⟨n⟩, equivShrink _ x⟩, by simpa using hx⟩
  have hj : (e j).comp K.cls (add_zero n) = x := by
    rw [hcls]
    exact (he j).trans (by simp [j])
  rw [← hj, DGExt.comp_assoc (p := n) (e j) K.cls K.iota (add_zero n) (add_zero 0) (by omega),
    K.comp_iota, DGExt.comp_zero]

/- A cellular object over `N`. -/
private structure Stage (G : M → Prop) (N : M) where
  /- The object. -/
  obj : M
  prop : G obj
  /- Its map to `N`. -/
  map : DGExt R 0 obj N

/- The next stage of the approximation. -/
private def Stage.next (H : CellularClosed (R := R) h G) {N : M} (A : Stage (R := R) G N) :
    Stage (R := R) G N :=
  let S := H.exists_step A.prop A.map
  ⟨S.choose, S.choose_spec.1, S.choose_spec.2.choose⟩

/- The map from a stage to the next one. -/
private def Stage.toNext (H : CellularClosed (R := R) h G) {N : M} (A : Stage (R := R) G N) :
    DGExt R 0 A.obj (A.next H).obj :=
  (H.exists_step A.prop A.map).choose_spec.2.choose_spec.choose

private theorem Stage.toNext_map (H : CellularClosed (R := R) h G) {N : M}
    (A : Stage (R := R) G N) :
    (A.toNext H).comp (A.next H).map (add_zero 0) = A.map :=
  (H.exists_step A.prop A.map).choose_spec.2.choose_spec.choose_spec.1

private theorem Stage.comp_toNext (H : CellularClosed (R := R) h G) {N : M} (A : Stage (R := R) G N)
    {r : I₀} {n : ℤ} (x : DGExt R n (h r) A.obj) (hx : x.comp A.map (add_zero n) = 0) :
    x.comp (A.toNext H) (add_zero n) = 0 :=
  (H.exists_step A.prop A.map).choose_spec.2.choose_spec.choose_spec.2 r n x hx

/- **Cellular approximation.** Every object with small cohomology receives a class from a
cellular object which is bijective on maps out of the objects `h r`. -/
theorem CellularClosed.exists_approximation (H : CellularClosed (R := R) h G) (N : M)
    (hN : ∀ (r : I₀) (n : ℤ), Small.{w} (DGExt R n (h r) N)) :
    ∃ N' : M, G N' ∧ ∃ q : DGExt R 0 N' N, ∀ (r : I₀) (n : ℤ), Function.Bijective
      (fun m : DGExt R n (h r) N' => m.comp q (add_zero n)) := by
  classical
  -- the first stage is surjective on maps out of the objects `h r`
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Stage (R := R) G N, ∀ (r : I₀) (n : ℤ) (x : DGExt R n (h r) N),
      ∃ y : DGExt R n (h r) A₀.obj, y.comp A₀.map (add_zero n) = x := by
    let J := Σ (r : I₀) (n : ULift.{w} ℤ), Shrink.{w} (DGExt R n.down (h r) N)
    obtain ⟨F, hF, π, e, he, -⟩ := H.exists_cover (N := N) (J := J) (fun j => j.1)
      (fun j => j.2.1.down) (fun j => (equivShrink _).symm j.2.2)
    refine ⟨⟨F, hF, π⟩, fun r n x => ⟨e ⟨r, ⟨n⟩, equivShrink _ x⟩, ?_⟩⟩
    exact (he ⟨r, ⟨n⟩, equivShrink _ x⟩).trans (by simp)
  let A : ℕ → Stage (R := R) G N := Nat.rec A₀ fun _ B => B.next H
  let i (k : ℕ) : DGExt R 0 (A k).obj (A (k + 1)).obj := (A k).toNext H
  have hi (k : ℕ) : (i k).comp (A (k + 1)).map (add_zero 0) = (A k).map := (A k).toNext_map H
  -- the direct sum of the stages, its projections and its shift
  obtain ⟨S, hS, ⟨K⟩⟩ := H.sum (fun k : ULift.{w} ℕ => (A k.down).obj) fun k => (A k.down).prop
  choose pr hpr using fun j : ℕ => (K.bijective (A j).obj 0).2 fun k =>
    if hk : k.down = j then hk ▸ DGExt.id R (A k.down).obj else 0
  obtain ⟨σ, hσ⟩ := (K.bijective S 0).2 fun k => (i k.down).comp (K.inj ⟨k.down + 1⟩) (add_zero 0)
  obtain ⟨p, hp⟩ := (K.bijective N 0).2 fun k => (A k.down).map
  replace hσ (k : ℕ) : (K.inj ⟨k⟩).comp σ (zero_add 0) =
    (i k).comp (K.inj ⟨k + 1⟩) (add_zero 0) := congrFun hσ ⟨k⟩
  replace hp (k : ℕ) : (K.inj ⟨k⟩).comp p (zero_add 0) = (A k).map := congrFun hp ⟨k⟩
  have hpr₁ (j : ℕ) : (K.inj ⟨j⟩).comp (pr j) (zero_add 0) = DGExt.id R (A j).obj := by
    simpa using congrFun (hpr j) ⟨j⟩
  have hpr₂ (j k : ℕ) (hk : k ≠ j) : (K.inj ⟨k⟩).comp (pr j) (zero_add 0) = 0 := by
    simpa [hk] using congrFun (hpr j) ⟨k⟩
  have hσ₀ : σ.comp (pr 0) (zero_add 0) = 0 := (K.bijective _ 0).1 (funext fun ⟨k⟩ => by
    change (K.inj ⟨k⟩).comp (σ.comp (pr 0) _) _ = (K.inj ⟨k⟩).comp 0 _
    rw [← DGExt.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (by omega), hσ,
      DGExt.comp_assoc _ _ _ (add_zero 0) (zero_add 0) (by omega), hpr₂ 0 (k + 1) (by omega),
      DGExt.comp_zero, DGExt.comp_zero])
  have hσ₁ (j : ℕ) : σ.comp (pr (j + 1)) (zero_add 0) = (pr j).comp (i j) (zero_add 0) :=
    (K.bijective _ 0).1 (funext fun ⟨k⟩ => by
      change (K.inj ⟨k⟩).comp (σ.comp (pr (j + 1)) _) _ = (K.inj ⟨k⟩).comp ((pr j).comp (i j) _) _
      rw [← DGExt.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (by omega), hσ,
        DGExt.comp_assoc _ _ _ (add_zero 0) (zero_add 0) (by omega),
        ← DGExt.comp_assoc (K.inj ⟨k⟩) _ _ (zero_add 0) (zero_add 0) (by omega)]
      by_cases hk : k = j
      · subst hk
        rw [hpr₁, hpr₁, DGExt.comp_id, DGExt.id_comp]
      · rw [hpr₂ (j + 1) (k + 1) (by omega), hpr₂ j k hk, DGExt.comp_zero, DGExt.zero_comp])
  -- the telescope
  obtain ⟨d, hd, hdδ⟩ := (DGExt.id R S - σ).exists_rep
  obtain ⟨T, hT, ⟨L⟩⟩ := H.cone d hd hS hS
  have hcls : L.cls = DGExt.id R S - σ := hdδ
  have hLp : L.cls.comp p (zero_add 0) = 0 := (K.bijective _ 0).1 (funext fun ⟨k⟩ => by
    change (K.inj ⟨k⟩).comp (L.cls.comp p _) _ = (K.inj ⟨k⟩).comp 0 _
    rw [hcls, DGExt.sub_comp, DGExt.id_comp, DGExt.comp_sub, hp,
      ← DGExt.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (by omega), hσ,
      DGExt.comp_assoc _ _ _ (add_zero 0) (zero_add 0) (by omega), hp, hi, sub_self,
      DGExt.comp_zero])
  obtain ⟨q, hq⟩ := L.exists_iota_comp_eq p hLp
  let t (k : ℕ) : DGExt R 0 (A k).obj T := (K.inj ⟨k⟩).comp L.iota (zero_add 0)
  have ht (k : ℕ) : t k = (i k).comp (t (k + 1)) (zero_add 0) := by
    have h1 := congrArg (fun y => (K.inj ⟨k⟩).comp y (zero_add 0)) L.comp_iota
    simp only [hcls, DGExt.sub_comp, DGExt.id_comp, DGExt.comp_sub, DGExt.comp_zero] at h1
    rw [← DGExt.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (by omega), hσ,
      DGExt.comp_assoc _ _ _ (add_zero 0) (zero_add 0) (by omega), sub_eq_zero] at h1
    exact h1
  have htq (k : ℕ) : (t k).comp q (zero_add 0) = (A k).map := by
    rw [DGExt.comp_assoc _ _ _ (zero_add 0) (zero_add 0) (by omega), hq, hp]
  refine ⟨T, hT, q, fun r n => ⟨?_, fun x => ?_⟩⟩
  · change Function.Injective (DGExt.compRight q (add_zero n))
    rw [injective_iff_map_eq_zero]
    intro x (hx : x.comp q (add_zero n) = 0)
    have hδ (m : ℤ) (y : DGExt R m (h r) S) (hy : y.comp L.cls (add_zero m) = 0) : y = 0 := by
      have h1 (j : ℕ) : y.comp (pr j) (add_zero m) =
          (y.comp σ (add_zero m)).comp (pr j) (add_zero m) := by
        rw [hcls, DGExt.comp_sub, DGExt.comp_id, sub_eq_zero] at hy
        rw [← hy]
      have h2 (j : ℕ) : y.comp (pr j) (add_zero m) = 0 := by
        induction j with
        | zero => rw [h1, DGExt.comp_assoc _ _ _ (add_zero m) (zero_add 0) (by omega), hσ₀,
            DGExt.comp_zero]
        | succ j ih => rw [h1, DGExt.comp_assoc _ _ _ (add_zero m) (zero_add 0) (by omega), hσ₁,
            ← DGExt.comp_assoc _ _ _ (add_zero m) (zero_add 0) (by omega), ih, DGExt.zero_comp]
      obtain ⟨s, z, rfl⟩ := K.finite r m y
      refine Finset.sum_eq_zero fun k hk => ?_
      have h3 := h2 k.down
      rw [DGExt.sum_comp, Finset.sum_eq_single k] at h3
      · rw [DGExt.comp_assoc _ _ _ (add_zero m) (zero_add 0) (by omega),
          show (K.inj k).comp (pr k.down) (zero_add 0) = _ from hpr₁ k.down, DGExt.comp_id] at h3
        rw [h3, DGExt.zero_comp]
      · intro l _ hl
        rw [DGExt.comp_assoc _ _ _ (add_zero m) (zero_add 0) (by omega),
          show (K.inj l).comp (pr k.down) (zero_add 0) = 0 from
            hpr₂ k.down l.down fun e => hl (ULift.down_injective e), DGExt.comp_zero]
      · exact fun h => (h hk).elim
    have h1 : x.comp L.pi rfl = 0 := hδ _ _ (by
      rw [DGExt.comp_assoc x _ _ rfl (add_zero 1) (by omega), L.pi_comp, DGExt.comp_zero])
    obtain ⟨y, rfl⟩ := L.exists_comp_iota_eq rfl x h1
    -- every class out of `h r` comes from a stage
    have hle (k l : ℕ) (hkl : k ≤ l) (z : DGExt R n (h r) (A k).obj) :
        ∃ z' : DGExt R n (h r) (A l).obj, z'.comp (t l) (add_zero n) = z.comp (t k)
          (add_zero n) := by
      induction l, hkl using Nat.le_induction with
      | base => exact ⟨z, rfl⟩
      | succ l _ ih =>
        obtain ⟨z', hz'⟩ := ih
        exact ⟨z'.comp (i l) (add_zero n), by
          rw [DGExt.comp_assoc _ _ _ (add_zero n) (zero_add 0) (by omega), ← ht, hz']⟩
    have hstage (s : Finset (ULift.{w} ℕ)) (z : ∀ k : ULift.{w} ℕ, DGExt R n (h r) (A k.down).obj) :
        ∃ (l : ℕ) (z' : DGExt R n (h r) (A l).obj), z'.comp (t l) (add_zero n) =
          (∑ k ∈ s, (z k).comp (K.inj k) (add_zero n)).comp L.iota (add_zero n) := by
      induction s using Finset.induction with
      | empty => exact ⟨0, 0, by simp⟩
      | insert k s hk ih =>
        obtain ⟨l, z', hz'⟩ := ih
        obtain ⟨a, ha⟩ := hle l (max l k.down) (le_max_left _ _) z'
        obtain ⟨b, hb⟩ := hle k.down (max l k.down) (le_max_right _ _) (z k)
        refine ⟨max l k.down, b + a, ?_⟩
        rw [Finset.sum_insert hk, DGExt.add_comp, DGExt.add_comp, ha, hb, hz',
          DGExt.comp_assoc (z k) _ _ (add_zero n) (zero_add 0) (by omega)]
    obtain ⟨s, z₀, rfl⟩ := K.finite r n y
    obtain ⟨l, z, hz⟩ := hstage s z₀
    have h2 : z.comp (A l).map (add_zero n) = 0 := by
      rw [← htq, ← DGExt.comp_assoc _ _ _ (add_zero n) (zero_add 0) (by omega), hz, hx]
    rw [← hz, ht, ← DGExt.comp_assoc _ _ _ (add_zero n) (zero_add 0) (by omega),
      (A l).comp_toNext H z h2, DGExt.zero_comp]
  · obtain ⟨y, rfl⟩ := hA₀ r n x
    refine ⟨y.comp (t 0) (add_zero n), ?_⟩
    change (y.comp (t 0) _).comp q _ = _
    rw [DGExt.comp_assoc _ _ _ (add_zero n) (zero_add 0) (by omega), htq]
    rfl

end Approximation

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints

end
