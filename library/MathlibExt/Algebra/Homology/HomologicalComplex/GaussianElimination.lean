/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Gaussian elimination in cochain complexes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Category
open HomologicalComplex

namespace CochainComplex

variable {V : Type*} [Category* V] [Preadditive V]

private lemma step (n : ℤ) : (ComplexShape.up ℤ).Rel n (n + 1) := rfl

/-- For an integer-indexed cochain complex `K` in a preadditive category and a map
`s : K.X (n + 1) ⟶ K.X n`, the family of maps `K.X i ⟶ K.X j` for `j + 1 = i` that is `s` when
`j = n` and zero otherwise. -/
private def singleBack (K : CochainComplex V ℤ) (n : ℤ) (s : K.X (n + 1) ⟶ K.X n)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) : K.X i ⟶ K.X j :=
  if hj : j = n then eqToHom (by rw [← hij, hj]) ≫ s ≫ eqToHom (congrArg K.X hj.symm) else 0

private lemma pivotMap_f (K : CochainComplex V ℤ) (n : ℤ) (s : K.X (n + 1) ⟶ K.X n) (i : ℤ) :
    (Homotopy.nullHomotopicMap' (singleBack K n s)).f i =
      if h : i = n then eqToHom (congrArg K.X h) ≫ K.d n (n + 1) ≫ s ≫
        eqToHom (congrArg K.X h.symm)
      else if h : i = n + 1 then eqToHom (congrArg K.X h) ≫ s ≫ K.d n (n + 1) ≫
        eqToHom (congrArg K.X h.symm)
      else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Homotopy.nullHomotopicMap'_f (step m) (step (m + 1))]
  by_cases h₀ : m + 1 = n
  · subst n
    simp [singleBack]
  · by_cases h₁ : m = n
    · subst m
      simp [singleBack]
    · simp [singleBack, h₀, h₁]

section Split

variable {K T : CochainComplex V ℤ} {X : ℤ → V} {Q : K ⟶ K}

private lemma conjugateTotal {A B M : V} [HasBinaryBiproduct A B] (u : M ≅ A ⊞ B) :
    ((u.hom ≫ biprod.fst) ≫ (biprod.inl ≫ u.inv)) +
      ((u.hom ≫ biprod.snd) ≫ (biprod.inr ≫ u.inv)) = 𝟙 M := by
  have ht : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (A ⊞ B) := biprod.total
  simpa only [assoc, comp_add, add_comp, id_comp, u.hom_inv_id] using
    congrArg (fun f => u.hom ≫ f ≫ u.inv) ht

/-- Let `Q` be a chain endomorphism of an integer-indexed cochain complex `K` in a preadditive
category. Suppose that in every degree `i` the maps `a i : X i ⟶ K.X i` and `b i : K.X i ⟶ X i`
satisfy `a i ≫ b i = 𝟙` and `Q.f i = b i ≫ a i`. Then, for all `i` and `j`, composing
`a i ≫ K.d i j` with `b j ≫ a j`, or `K.d i j ≫ b j` with `b i ≫ a i` on the left, changes
nothing. -/
private lemma summandComm {a : ∀ i, X i ⟶ K.X i} {b : ∀ i, K.X i ⟶ X i}
    (hab : ∀ i, a i ≫ b i = 𝟙 _) (hQ : ∀ i, Q.f i = b i ≫ a i) (i j : ℤ) :
    a i ≫ K.d i j ≫ b j ≫ a j = a i ≫ K.d i j ∧
      b i ≫ a i ≫ K.d i j ≫ b j = K.d i j ≫ b j := by
  have h : K.d i j ≫ b j ≫ a j = b i ≫ a i ≫ K.d i j := by
    simpa only [hQ, assoc] using (Q.comm i j).symm
  exact ⟨by rw [h, reassoc_of% hab i], by rw [← reassoc_of% h, hab, comp_id]⟩

/-- For integer-indexed cochain complexes `K` and `T` in a preadditive category, the chain map
`T ⟶ K` with components `a i`, given `a i ≫ b i = 𝟙` in every degree, a chain endomorphism `Q` of
`K` with `Q.f i = b i ≫ a i`, and `a i ≫ K.d i j ≫ b j = T.d i j` for all `i` and `j`. -/
private abbrev summandIn {a : ∀ i, T.X i ⟶ K.X i} {b : ∀ i, K.X i ⟶ T.X i}
    (hab : ∀ i, a i ≫ b i = 𝟙 _) (hQ : ∀ i, Q.f i = b i ≫ a i)
    (hT : ∀ i j, a i ≫ K.d i j ≫ b j = T.d i j) : T ⟶ K where
  f := a
  comm' i j _ := by rw [← hT, assoc, assoc, (summandComm hab hQ i j).1]

/-- For integer-indexed cochain complexes `K` and `T` in a preadditive category, the chain map
`K ⟶ T` with components `b i`, given `a i ≫ b i = 𝟙` in every degree, a chain endomorphism `Q` of
`K` with `Q.f i = b i ≫ a i`, and `a i ≫ K.d i j ≫ b j = T.d i j` for all `i` and `j`. -/
private abbrev summandOut {a : ∀ i, T.X i ⟶ K.X i} {b : ∀ i, K.X i ⟶ T.X i}
    (hab : ∀ i, a i ≫ b i = 𝟙 _) (hQ : ∀ i, Q.f i = b i ≫ a i)
    (hT : ∀ i j, a i ≫ K.d i j ≫ b j = T.d i j) : K ⟶ T where
  f := b
  comm' i j _ := by rw [← hT, (summandComm hab hQ i j).2]

variable [HasBinaryBiproducts V] (e : ∀ i, K.X i ≅ X i ⊞ T.X i)

private noncomputable abbrev leftIn (i : ℤ) : X i ⟶ K.X i := biprod.inl ≫ (e i).inv
private noncomputable abbrev leftOut (i : ℤ) : K.X i ⟶ X i := (e i).hom ≫ biprod.fst
private noncomputable abbrev rightIn (i : ℤ) : T.X i ⟶ K.X i := biprod.inr ≫ (e i).inv
private noncomputable abbrev rightOut (i : ℤ) : K.X i ⟶ T.X i := (e i).hom ≫ biprod.snd

/-- For isomorphisms `e i : K.X i ≅ X i ⊞ T.X i` in a preadditive category with binary biproducts,
the inclusion of the first summand `X i` followed by the projection onto it is the identity. -/
private lemma leftInOut (i : ℤ) : leftIn e i ≫ leftOut e i = 𝟙 _ := by simp

/-- For isomorphisms `e i : K.X i ≅ X i ⊞ T.X i` in a preadditive category with binary biproducts,
the inclusion of the second summand `T.X i` followed by the projection onto it is the identity. -/
private lemma rightInOut (i : ℤ) : rightIn e i ≫ rightOut e i = 𝟙 _ := by simp

variable {e}

/-- For isomorphisms `e i : K.X i ≅ X i ⊞ T.X i` in a preadditive category with binary biproducts
and a chain endomorphism `Q` of `K` that is in every degree the projection onto the second summand
followed by its inclusion, `𝟙 K - Q` is in every degree the projection onto the first summand
followed by its inclusion. -/
private lemma leftTotal (hq : ∀ i, Q.f i = rightOut e i ≫ rightIn e i) (i : ℤ) :
    (𝟙 K - Q).f i = leftOut e i ≫ leftIn e i := by
  simp only [sub_f_apply, id_f, hq, ← conjugateTotal (e i), add_sub_cancel_right]

private noncomputable abbrev complement (hq : ∀ i, Q.f i = rightOut e i ≫ rightIn e i) :
    CochainComplex V ℤ where
  X := X
  d i j := leftIn e i ≫ K.d i j ≫ leftOut e j
  shape i j hij := by simp [K.shape i j hij]
  d_comp_d' i j k _ _ := by
    rw [assoc (leftIn e i), assoc (K.d i j), (summandComm (leftInOut e) (leftTotal hq) j k).2,
      K.d_comp_d_assoc, zero_comp, comp_zero]

private noncomputable def complementIso (hq : ∀ i, Q.f i = rightOut e i ≫ rightIn e i)
    (hd : ∀ i j, rightIn e i ≫ K.d i j ≫ rightOut e j = T.d i j) :
    K ≅ complement hq ⊞ T where
  hom := biprod.lift
    (summandOut (T := complement hq) (leftInOut e) (leftTotal hq) fun _ _ => rfl)
    (summandOut (rightInOut e) hq hd)
  inv := biprod.desc
    (summandIn (T := complement hq) (leftInOut e) (leftTotal hq) fun _ _ => rfl)
    (summandIn (rightInOut e) hq hd)
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact HomologicalComplex.hom_ext _ _ fun i => conjugateTotal (e i)
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> ext i <;> simp

private lemma strongRetract {L : CochainComplex V ℤ} (u : K ≅ L ⊞ T) (h : Homotopy (𝟙 T) 0) :
    ∃ v : HomotopyEquiv K L, v.hom = u.hom ≫ biprod.fst ∧ v.inv = biprod.inl ≫ u.inv ∧
      v.inv ≫ v.hom = 𝟙 L ∧
      (∀ i j, v.inv.f i ≫ v.homotopyHomInvId.hom i j = 0) ∧
      (∀ i j, v.homotopyHomInvId.hom i j ≫ v.hom.f j = 0) := by
  let p : K ⟶ L := u.hom ≫ biprod.fst
  let t : L ⟶ K := biprod.inl ≫ u.inv
  let a : T ⟶ K := biprod.inr ≫ u.inv
  let b : K ⟶ T := u.hom ≫ biprod.snd
  have ht : t ≫ p = 𝟙 L := by simp [t, p]
  have hb : p ≫ t + b ≫ a = 𝟙 K := conjugateTotal u
  let k := (h.compLeft b).compRight a
  let hc : Homotopy (p ≫ t) (𝟙 K) :=
    (Homotopy.ofEq (by simp)).trans
      (((Homotopy.refl (p ≫ t)).add k.symm).trans (Homotopy.ofEq (by simpa using hb)))
  refine ⟨⟨p, t, hc, Homotopy.ofEq ht⟩, rfl, rfl, ht, fun i j => ?_, fun i j => ?_⟩
  · have hz : t.f i ≫ b.f i = 0 := by rw [← comp_f]; simp [t, b]
    simp [hc, k, reassoc_of% hz]
  · have hz : a.f j ≫ p.f j = 0 := by rw [← comp_f]; simp [a, p]
    simp [hc, k, hz]

end Split

/-- **Gaussian elimination.** Let `K` be an integer-indexed cochain complex in a preadditive
category with a zero object and binary biproducts. Suppose its differential from degree `n` to
`n + 1` has blocks `φ.hom`, `γ`, `δ`, `ε` in the coordinates `e₀`, `e₁`, with the first block an
isomorphism. There is a cochain complex `L` with the complementary objects `C` and `E` in those
degrees, the projected incoming differential, the Schur complement `ε - δ ≫ φ.inv ≫ γ`, and the
restricted outgoing differential. The other objects and differentials are unchanged up to the
specified identifications. The two-term complex `B ⟶ D` with differential `φ.hom` is contractible
and splits off as a direct summand of `K`. The projection and inclusion of `L` are a homotopy
equivalence with strict retraction and homotopy annihilated by the inclusion and projection.

Source: [D. Bar-Natan, *Fast Khovanov homology computations* (Lemma 4.2)][barnatan2007fastkhovanov]
(not read; unverified). -/
theorem gaussianElimination [HasZeroObject V] [HasBinaryBiproducts V]
    (K : CochainComplex V ℤ) (n : ℤ) {B C D E : V}
    (e₀ : K.X n ≅ B ⊞ C) (e₁ : K.X (n + 1) ≅ D ⊞ E)
    (φ : B ≅ D) (δ : C ⟶ D) (γ : B ⟶ E) (ε : C ⟶ E)
    (hmatrix : e₀.inv ≫ K.d n (n + 1) ≫ e₁.hom = Biprod.ofComponents φ.hom γ δ ε) :
    let T := double φ.hom (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)
    ∃ (L : CochainComplex V ℤ) (eC : L.X n ≅ C) (eE : L.X (n + 1) ≅ E)
      (eOutside : ∀ i, i ≠ n → i ≠ n + 1 → (L.X i ≅ K.X i)),
      (∀ (i j : ℤ) (hi : i ≠ n) (hi' : i ≠ n + 1) (hj : j ≠ n) (hj' : j ≠ n + 1),
        L.d i j ≫ (eOutside j hj hj').hom = (eOutside i hi hi').hom ≫ K.d i j) ∧
      (eOutside (n - 1) (by omega) (by omega)).inv ≫ L.d (n - 1) n ≫ eC.hom =
        K.d (n - 1) n ≫ e₀.hom ≫ biprod.snd ∧
      eC.inv ≫ L.d n (n + 1) ≫ eE.hom = ε - δ ≫ φ.inv ≫ γ ∧
      eE.inv ≫ L.d (n + 1) (n + 1 + 1) ≫ (eOutside (n + 1 + 1) (by omega) (by omega)).hom =
        biprod.inr ≫ e₁.inv ≫ K.d (n + 1) (n + 1 + 1) ∧
      Nonempty (Homotopy (𝟙 T) 0) ∧
      ∃ (u : K ≅ L ⊞ T) (v : HomotopyEquiv K L),
        v.hom = u.hom ≫ biprod.fst ∧ v.inv = biprod.inl ≫ u.inv ∧ v.inv ≫ v.hom = 𝟙 L ∧
        (∀ i j, v.inv.f i ≫ v.homotopyHomInvId.hom i j = 0) ∧
        (∀ i j, v.homotopyHomInvId.hom i j ≫ v.hom.f j = 0) := by
  intro T
  have hn : n ≠ n + 1 := by omega
  let A₀ := Biprod.unipotentLower (-(δ ≫ φ.inv))
  let A₁ := Biprod.unipotentUpper (-(φ.inv ≫ γ))
  let a₀ := e₀ ≪≫ A₀.symm
  let a₁ := e₁ ≪≫ A₁
  let τ := ε - δ ≫ φ.inv ≫ γ
  have hdiag : a₀.inv ≫ K.d n (n + 1) ≫ a₁.hom = biprod.map φ.hom τ := by
    change (A₀.hom ≫ e₀.inv) ≫ K.d n (n + 1) ≫ (e₁.hom ≫ A₁.hom) = _
    calc
      _ = A₀.hom ≫ (e₀.inv ≫ K.d n (n + 1) ≫ e₁.hom) ≫ A₁.hom := by simp only [assoc]
      _ = _ := by
        rw [hmatrix]
        have hInv : inv φ.hom = φ.inv := (IsIso.eq_inv_of_hom_inv_id φ.hom_inv_id).symm
        simpa only [Biprod.gaussian', A₀, A₁, τ, neg_comp, hInv] using
          (Biprod.gaussian' φ.hom γ δ ε).2.2.2
  have hmiddle : K.d n (n + 1) = a₀.hom ≫ biprod.map φ.hom τ ≫ a₁.inv := by
    rw [← hdiag]
    simp
  let X (i : ℤ) : V := if i = n then C else if i = n + 1 then E else K.X i
  let x₀ : X n ≅ C := eqToIso (by simp [X])
  let x₁ : X (n + 1) ≅ E := eqToIso (by simp [X, hn.symm])
  let xOut (i : ℤ) (hi : i ≠ n) (hi' : i ≠ n + 1) : X i ≅ K.X i :=
    eqToIso (by simp [X, hi, hi'])
  let t₀ : T.X n ≅ B := doubleXIso₀ φ.hom (step n)
  let t₁ : T.X (n + 1) ≅ D := doubleXIso₁ φ.hom (step n) hn
  let g₀ : K.X n ≅ X n ⊞ T.X n := a₀ ≪≫ biprod.braiding _ _ ≪≫ biprod.mapIso x₀.symm t₀.symm
  let g₁ : K.X (n + 1) ≅ X (n + 1) ⊞ T.X (n + 1) :=
    a₁ ≪≫ biprod.braiding _ _ ≪≫ biprod.mapIso x₁.symm t₁.symm
  let g (i : ℤ) : K.X i ≅ X i ⊞ T.X i :=
    if h₀ : i = n then by subst i; exact g₀
    else if h₁ : i = n + 1 then by subst i; exact g₁
    else (xOut i h₀ h₁).symm ≪≫ isoBiprodZero (isZero_double_X _ _ _ h₀ h₁)
  have hg₀ : g n = g₀ := by simp [g]
  have hg₁ : g (n + 1) = g₁ := by simp [g, hn.symm]
  have hin (i : ℤ) (hi : i ≠ n) (hi' : i ≠ n + 1) : leftIn g i = (xOut i hi hi').hom := by
    simp [leftIn, g, hi, hi']
  have hout (i : ℤ) (hi : i ≠ n) (hi' : i ≠ n + 1) : leftOut g i = (xOut i hi hi').inv := by
    simp [leftOut, g, hi, hi']
  let s : K.X (n + 1) ⟶ K.X n := a₁.hom ≫ biprod.fst ≫ φ.inv ≫ biprod.inl ≫ a₀.inv
  let Q := Homotopy.nullHomotopicMap' (singleBack K n s)
  have hq (i : ℤ) : Q.f i = rightOut g i ≫ rightIn g i := by
    change (Homotopy.nullHomotopicMap' _).f i = _
    rw [pivotMap_f]
    by_cases h₀ : i = n
    · subst i
      simp [rightOut, rightIn, hg₀, g₀, hmiddle, s, assoc, biprod.lift_eq]
    · by_cases h₁ : i = n + 1
      · subst i
        simp [rightOut, rightIn, hg₁, g₁, hn.symm, hmiddle, s, assoc, biprod.lift_eq]
      · simp only [h₀, h₁, dite_false]
        rw [(isZero_double_X φ.hom (step n) i h₀ h₁).eq_of_tgt (rightOut g i) 0, zero_comp]
  have hd (i j : ℤ) : rightIn g i ≫ K.d i j ≫ rightOut g j = T.d i j := by
    by_cases hij : (ComplexShape.up ℤ).Rel i j
    · change i + 1 = j at hij
      subst j
      by_cases hi : i = n
      · subst i
        simp [rightIn, rightOut, hg₀, hg₁, T, g₀, g₁, hmiddle, double_d _ _ hn, assoc,
          biprod.lift_eq, t₀, t₁]
      · by_cases hi' : i = n + 1
        · exact (isZero_double_X φ.hom (step n) (i + 1) (by omega) (by omega)).eq_of_tgt _ _
        · exact (isZero_double_X φ.hom (step n) i hi hi').eq_of_src _ _
    · simp [K.shape i j hij, T.shape i j hij]
  let U := complementIso hq hd
  let a := summandIn (rightInOut g) hq hd
  let b := summandOut (rightInOut g) hq hd
  have hab : 𝟙 T = (a ≫ Q) ≫ b := HomologicalComplex.hom_ext _ _ fun i => by
    change 𝟙 _ = (rightIn g i ≫ Q.f i) ≫ rightOut g i
    simp [hq]
  let hT : Homotopy (𝟙 T) 0 := (Homotopy.ofEq hab).trans <|
    (((Homotopy.nullHomotopy' (singleBack K n s)).compLeft a).compRight b).trans
      (Homotopy.ofEq (by simp))
  refine ⟨complement hq, x₀, x₁, xOut, ?_, ?_, ?_, ?_, ⟨hT⟩, U, strongRetract U hT⟩
  · intro i j hi hi' hj hj'
    change (leftIn g i ≫ K.d i j ≫ leftOut g j) ≫ (xOut j hj hj').hom = _
    rw [hin i hi hi', hout j hj hj']
    simp
  · change (xOut (n - 1) (by omega) (by omega)).inv ≫
      (leftIn g (n - 1) ≫ K.d (n - 1) n ≫ leftOut g n) ≫ x₀.hom = _
    rw [hin (n - 1) (by omega) (by omega)]
    simp [leftOut, hg₀, g₀, a₀, A₀, assoc]
  · change x₀.inv ≫ (leftIn g n ≫ K.d n (n + 1) ≫ leftOut g (n + 1)) ≫ x₁.hom = _
    simp [leftIn, leftOut, hg₀, hg₁, g₀, g₁, hmiddle, τ, assoc, biprod.lift_eq]
  · change x₁.inv ≫ (leftIn g (n + 1) ≫ K.d (n + 1) (n + 1 + 1) ≫ leftOut g (n + 1 + 1)) ≫
      (xOut (n + 1 + 1) (by omega) (by omega)).hom = _
    rw [hout (n + 1 + 1) (by omega) (by omega)]
    simp [leftIn, hg₁, g₁, a₁, A₁, assoc, biprod.lift_eq, Biprod.ofComponents]

end CochainComplex
