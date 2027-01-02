/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.QuasicategoricalModels
public import MathlibExt.AlgebraicTopology.NativeQuasicategoryFunctors
import MathlibExt.AlgebraicTopology.Quasicategory.SpecialOuterHorn
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The core of a quasicategory

`quasicategory_core_kan` proves that the subcomplex of equivalence edges is Kan.
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted

open CategoryTheory
open MathlibExt.AlgebraicTopology.QuasicategoricalModels

universe u v w

section Helpers

open Limits SSet Opposite
open scoped Simplicial

variable {X : SSet.{u}} {n : ℕ}

private def d (X : SSet) {n : ℕ} (i : ℕ) (x : X _⦋n + 1⦌) : X _⦋n⦌ :=
  X.δ (if h : i < n + 2 then ⟨i, h⟩ else 0) x

private lemma dd (x : X _⦋n + 2⦌) {i j : ℕ} (h : i ≤ j) (hj : j ≤ n + 1) :
    d X i (d X (j + 1) x) = d X j (d X i x) := by
  simp only [d, dite_eq_left (show i < n + 2 by omega), dite_eq_left (show i < n + 3 by omega),
    dite_eq_left (show j < n + 2 by omega), dite_eq_left (show j + 1 < n + 3 by omega)]
  exact X.δ_comp_δ_apply (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) h x

/-- Every compatible family of faces of an `(n + 2)`-simplex in `X` missing face `k`
has a filler in `X`. -/
private def Fill (X : SSet) (n : ℕ) (k : Fin (n + 3)) :=
  ∀ f : ∀ i : Fin (n + 3), i ≠ k → X _⦋n + 1⦌, HornCompat f →
    ∃ x : X _⦋n + 2⦌, ∀ i hi, X.δ i x = f i hi

/-- In every dimension `n + 2`, `X` fills horns missing a face strictly between the endpoints. -/
private def Inner (X : SSet) :=
  ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last _ → Fill X n k

private lemma inner [Quasicategory X] : Inner X := by
  intro n k hk hkn f hf
  have lift := (hornLift_iff (terminal.from X) (n + 1) k).mpr
    (Quasicategory.hasLiftingProperty X terminalIsTerminal hk hkn)
  obtain ⟨x, hx, -⟩ := lift f ((terminal.from X).app _ (X.σ 0 (f 0 hk.ne))) hf
    (fun _ _ => yonedaEquiv.symm.injective (Subsingleton.elim _ _))
  exact ⟨x, hx⟩

private lemma ds00 (x : X _⦋n⦌) : d X 0 (X.σ 0 x) = x :=
  X.δ_comp_σ_self_apply 0 x

private lemma ds10 (x : X _⦋n⦌) : d X 1 (X.σ 0 x) = x :=
  X.δ_comp_σ_succ_apply 0 x

/-- If every compatible family of `(n + 1)`-simplices of `X`, indexed by the faces `i ≠ k` of
`Δ[n + 2]`, has a filler, then every compatible family `f` of maps `Δ[n + 1] ⟶ X` indexed by the
same faces consists of the restrictions of a map `Δ[n + 2] ⟶ X`. -/
private lemma fillHom {k : Fin (n + 3)} (h : Fill X n k)
    (f : ∀ i : Fin (n + 3), i ≠ k → (Δ[n + 1] ⟶ X)) (hf : horn.IsCompatible f) :
    ∃ φ : Δ[n + 2] ⟶ X, ∀ i (hi : i ≠ k), stdSimplex.δ i ≫ φ = f i hi := by
  obtain ⟨x, hx⟩ := h _ ((hornCompat_iff f).mpr hf)
  refine ⟨yonedaEquiv.symm x, fun i hi => ?_⟩
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, hx i hi, Equiv.symm_apply_apply]

/-- If every compatible family of faces of an inner horn in `X` has a filler, then `X` is a
quasicategory. -/
private lemma quasi (h : Inner X) : Quasicategory X where
  hornFilling' n k f hk hkn := by
    obtain ⟨φ, hφ⟩ := fillHom (h n k hk hkn) _ (horn.IsCompatible.of_hom f)
    exact ⟨φ, horn.hom_ext' fun i hi => by rw [horn.ι_ι_assoc, hφ]⟩

private lemma leftFill (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x) (n : ℕ) :
    Fill X n 0 := by
  intro f hf
  have := quasi h
  have : Quasicategory (⊤_ SSet.{u}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).mpr ⟨innerFibrations.id_mem _⟩
  obtain ⟨x, hx, -⟩ := exists_outerHorn_lift n (terminal.from X) f
    ((terminal.from X).app _ (X.σ 0 (f _ Fin.last_pos.ne'))) hf
    (fun _ _ => yonedaEquiv.symm.injective (Subsingleton.elim _ _)) (e _)
  exact ⟨x, hx⟩

/-- Suppose degreewise bijections from `X` to `Y` reverse face indices. If `Y` fills
`(n + 2)`-horns missing the reversed index of `k`, then `X` fills those missing `k`. -/
private lemma reverseFill {Y : SSet.{u}} (e : ∀ m : ℕ, X _⦋m⦌ ≃ Y _⦋m⦌)
    (he : ∀ {m : ℕ} (i : Fin (m + 2)) (x : X _⦋m + 1⦌), Y.δ i (e _ x) = e _ (X.δ i.rev x))
    (k : Fin (n + 3)) (h : Fill Y n k.rev) : Fill X n k := by
  intro f hf
  obtain ⟨y, hy⟩ := h (fun i hi => e _ (f i.rev (Fin.rev_ne_iff.mpr hi))) (by
    intro i j hi hj hij
    rw [he, he, Fin.rev_pred, Fin.rev_castPred]
    exact congrArg (e n) (hf j.rev i.rev (Fin.rev_ne_iff.mpr hj) (Fin.rev_ne_iff.mpr hi)
      (Fin.rev_lt_rev.mpr hij)).symm)
  obtain ⟨x, rfl⟩ := (e _).surjective y
  refine ⟨x, fun i hi => (e _).injective ?_⟩
  simpa only [he, Fin.rev_rev] using hy i.rev (Fin.rev_injective.ne hi)

private lemma opInv (e : ∀ x, IsEquivalenceEdge X x) (x : X.op _⦋1⦌) :
    IsEquivalenceEdge X.op x := by
  obtain ⟨g, a, b, a2, a0, a1, b2, b0, b1⟩ := e (opObjEquiv x)
  refine ⟨opObjEquiv.symm g, opObjEquiv.symm b, opObjEquiv.symm a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply opObjEquiv.injective
    simp only [op_δ, op_σ, Equiv.apply_symm_apply]
  exacts [b0, b2, b1, a0, a2, a1]

private lemma opInner (h : Inner X) : Inner X.op := by
  intro n k hk hkn
  apply reverseFill (Y := X) (fun _ => opObjEquiv) (fun i x => δ_opObjEquiv X i x) k
  exact h n k.rev (Fin.lt_rev_iff.mpr (by simpa using hkn))
    (Fin.rev_lt_iff.mpr (by simpa using hk))

/-- If `X` fills inner horns and every edge of `X` is an equivalence, then it fills
`(n + 2)`-horns for every missing face `k`. -/
private lemma allFill (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x)
    (n : ℕ) (k : Fin (n + 3)) : Fill X n k := by
  rcases (Fin.zero_le k).eq_or_lt with rfl | hk
  · exact leftFill h e n
  rcases (Fin.le_last k).lt_or_eq with hkn | rfl
  · exact h n k hk hkn
  apply reverseFill (Y := X.op) (fun _ => opObjEquiv.symm) (fun i x => by simp) _
  rw [Fin.rev_last]
  exact leftFill (opInner h) (opInv e) n

private lemma kan (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x) : KanComplex X := by
  rw [KanComplex.iff]
  intro n k f hf
  cases n with
  | zero =>
    fin_cases k
    · refine ⟨yonedaEquiv.symm (X.σ 0 (yonedaEquiv (f 1 (by decide)))), ?_⟩
      intro i hi
      fin_cases i
      · contradiction
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      exact (congrArg yonedaEquiv.symm (ds10 _)).trans (Equiv.symm_apply_apply _ _)
    · refine ⟨yonedaEquiv.symm (X.σ 0 (yonedaEquiv (f 0 (by decide)))), ?_⟩
      intro i hi
      fin_cases i
      · rw [stdSimplex.δ_comp_yonedaEquiv_symm]
        exact (congrArg yonedaEquiv.symm (ds00 _)).trans (Equiv.symm_apply_apply _ _)
      · contradiction
  | succ n => exact fillHom (allFill h e n k) f hf

private lemma invData {x y : X _⦋0⦌} (f : Edge x y) :
    IsEquivalenceEdge X f.edge ↔ Nonempty (Edge.InvStruct f) := by
  constructor
  · rintro ⟨g, a, b, a2, a0, a1, b2, b0, b1⟩
    have gs : X.δ 1 g = y := by
      rw [← a0, ← f.tgt_eq, ← a2]
      exact (dd a (i := 0) (j := 1) (by decide) (by decide)).symm
    have gt : X.δ 0 g = x := by
      rw [← b2, ← f.src_eq, ← b0]
      exact dd b (i := 0) (j := 1) (by decide) (by decide)
    rw [f.src_eq] at a1
    rw [f.tgt_eq] at b1
    exact ⟨⟨Edge.mk g gs gt, .mk a a2 a0 a1, .mk b b2 b0 b1⟩⟩
  · rintro ⟨i⟩
    refine ⟨i.inv.edge, i.homInvId.simplex, i.invHomId.simplex,
      i.homInvId.d₂, i.homInvId.d₀, ?_, i.invHomId.d₂, i.invHomId.d₀, ?_⟩
    · rw [f.src_eq]
      exact i.homInvId.d₁
    · rw [f.tgt_eq]
      exact i.invHomId.d₁

private lemma compEdge [Quasicategory X] (s : X _⦋2⦌)
    (h₂ : IsEquivalenceEdge X (X.δ 2 s)) (h₀ : IsEquivalenceEdge X (X.δ 0 s)) :
    IsEquivalenceEdge X (X.δ 1 s) := by
  obtain ⟨x, y, z, f, g, k, t, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [t.d₂, invData] at h₂
  rw [t.d₀, invData] at h₀
  rw [t.d₁, invData]
  obtain ⟨a⟩ := h₂
  obtain ⟨b⟩ := h₀
  let c := b.inv.compStruct a.inv
  exact ⟨⟨_, Edge.assoc t (Edge.assoc' b.homInvId c (.idComp _)) a.homInvId,
    Edge.assoc c (Edge.assoc' a.invHomId t (.idComp _)) b.invHomId⟩⟩

private lemma coreEdge (f : (core X) _⦋1⦌) : IsEquivalenceEdge X f.val := by
  have eq : edgeInclusion (n := ⦋1⦌) 0 1 (by decide) = 𝟙 _ := by
    ext i
    fin_cases i <;> rfl
  have h := f.property 0 1 (by decide)
  rw [eq, op_id, X.map_id] at h
  exact h

private lemma memEdge (f : X _⦋1⦌) (hf : IsEquivalenceEdge X f) :
    f ∈ (coreSubcomplex X).obj _ := by
  change ∀ i j : Fin 2, ∀ h : i ≤ j,
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋1⦌) i j h).op f)
  intro i j hij
  by_cases h : i = j
  · subst j
    let v := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
    have eq : edgeInclusion i i hij = SimplexCategory.σ 0 ≫ v := by
      ext k
      fin_cases k <;> rfl
    rw [eq, op_comp, X.map_comp, ConcreteCategory.comp_apply]
    exact (invData (Edge.id (X.map v.op f))).2 ⟨.invStructId _⟩
  · have eq : edgeInclusion i j hij = 𝟙 _ := by
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      ext k
      fin_cases k <;> rfl
    rw [eq, op_id, X.map_id]
    exact hf

private lemma viaFace (s : X _⦋n + 1⦌) (i j : Fin (n + 2)) (h : i ≤ j)
    (k : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k)
    (hs : X.δ k s ∈ (coreSubcomplex X).obj _) :
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋n + 1⦌) i j h).op s) := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  have hij : i ≤ j := (Fin.succAboveOrderEmb k).le_iff_le.mp h
  have eq := edgeInclusion_comp (SimplexCategory.δ k) i j hij
  change _ = edgeInclusion (n := ⦋n + 1⦌) _ _ h at eq
  rw [← eq, op_comp, X.map_comp, ConcreteCategory.comp_apply]
  exact hs i j hij

private lemma memTriangle [Quasicategory X] (s : X _⦋2⦌)
    (h₂ : IsEquivalenceEdge X (X.δ 2 s)) (h₀ : IsEquivalenceEdge X (X.δ 0 s)) :
    s ∈ (coreSubcomplex X).obj _ := by
  change ∀ i j : Fin 3, ∀ h : i ≤ j,
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋2⦌) i j h).op s)
  intro i j hij
  by_cases h : i ≠ 0 ∧ j ≠ 0
  · exact viaFace s i j hij 0 h.1 h.2 (memEdge _ h₀)
  by_cases h' : i ≠ 2 ∧ j ≠ 2
  · exact viaFace s i j hij 2 h'.1 h'.2 (memEdge _ h₂)
  have h1 : i ≠ 1 ∧ j ≠ 1 := by
    revert h h' hij
    revert i j
    decide
  exact viaFace s i j hij 1 h1.1 h1.2 (memEdge _ (compEdge s h₂ h₀))

private lemma coreInv [Quasicategory X] (f : (core X) _⦋1⦌) :
    IsEquivalenceEdge (core X) f := by
  let e := Edge.mk f.val rfl rfl
  obtain ⟨i⟩ := (invData e).mp (coreEdge f)
  have hg := (invData i.inv).mpr ⟨i.invStructInv⟩
  have ha := memTriangle i.homInvId.simplex
    (i.homInvId.d₂.symm ▸ coreEdge f) (i.homInvId.d₀.symm ▸ hg)
  have hb := memTriangle i.invHomId.simplex
    (i.invHomId.d₂.symm ▸ hg) (i.invHomId.d₀.symm ▸ coreEdge f)
  exact ⟨⟨_, memEdge _ hg⟩, ⟨_, ha⟩, ⟨_, hb⟩, Subtype.ext i.homInvId.d₂,
    Subtype.ext i.homInvId.d₀, Subtype.ext i.homInvId.d₁, Subtype.ext i.invHomId.d₂,
    Subtype.ext i.invHomId.d₀, Subtype.ext i.invHomId.d₁⟩

private lemma coreInner [Quasicategory X] : Inner (core X) := by
  intro n k hk hkn f hf
  obtain ⟨s, hs⟩ := inner (X := X) n k hk hkn (fun i hi => (f i hi).val) (by
    intro i j hi hj hij
    exact congrArg Subtype.val (hf i j hi hj hij))
  have mem : s ∈ (coreSubcomplex X).obj _ := by
    cases n with
    | zero =>
      apply memTriangle
      · rw [hs 2 hkn.ne']
        exact coreEdge _
      · rw [hs 0 hk.ne]
        exact coreEdge _
    | succ n =>
      intro i j hij
      have bound : ({i, j, k} : Finset (Fin (n + 4))).card <
          (Finset.univ : Finset (Fin (n + 4))).card :=
        Finset.card_le_three.trans_lt (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
      obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      refine viaFace s i j hij m (Ne.symm hm.1) (Ne.symm hm.2.1) ?_
      rw [hs m hm.2.2]
      exact (f m hm.2.2).property
  exact ⟨⟨s, mem⟩, fun i hi => Subtype.ext (hs i hi)⟩

end Helpers

/-- The actual equivalence-edge core of a quasicategory is a Kan complex. -/
public theorem quasicategory_core_kan (X : SSet) [SSet.Quasicategory X] :
  SSet.KanComplex (core X) := by
  exact kan coreInner coreInv

end WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted
