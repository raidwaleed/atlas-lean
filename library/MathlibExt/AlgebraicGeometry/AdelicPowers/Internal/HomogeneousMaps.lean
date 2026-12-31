/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
public import MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
public import MathlibExt.AlgebraicGeometry.Modules.IsFrameOn
public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
import MathlibExt.AlgebraicGeometry.DFLineMapDescent
import MathlibExt.AlgebraicGeometry.DivisorPullbackTensors
import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.Modules.PullbackStalk
import MathlibExt.AlgebraicGeometry.SheafTensorSections
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Homogeneous maps of sections of line bundles

A homogeneous map of degree `n` between sheaves of modules `L` and `Q` on a scheme sends a section
of `L` over an open subset to a section of `Q` over the same open subset, satisfies
`φ (a • s) = a ^ n • φ s` for functions `a`, commutes with restriction and sends frames to frames.
The main example is the tensor power `s ↦ s ^ ⊗ n`.

## Main results

* `exists_iso_of_homogeneousMaps`: two homogeneous maps of the same degree from a line bundle have
  isomorphic targets, by an isomorphism carrying the values of the first to those of the second.
* `exists_iso_power_power`: the line bundles `(L ^ ⊗ d) ^ ⊗ r` and `(L ^ ⊗ r) ^ ⊗ d` are
  isomorphic, by an isomorphism sending `(s ^ ⊗ d) ^ ⊗ r` to `(s ^ ⊗ r) ^ ⊗ d`.
* `exists_pullback_power`: tensor powers commute with pullback, compatibly with sections.
* `HomogeneousMap.pullback`: the pullback of a homogeneous map along a morphism of schemes.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (moduleTensor power)
open AlgebraicGeometry.Scheme.Modules (IsFrameOn isFrameOn_iso_app)
open AlgebraicGeometry.Scheme.Modules.TestSection (exists_frame)

namespace MathlibExt.AlgebraicGeometry.AdelicPowers.Internal

section Relation

universe u

variable {X : Scheme.{u}} {M M' : X.Modules}

-- Let `R` be a relation between the sections of two sheaves of modules `M` and `M'` over the same
-- open subsets which is compatible with restriction, addition and multiplication by functions,
-- relates every section of `M` to at most one section of `M'`, locally relates every section of `M`
-- to some section of `M'`, and holds as soon as it holds locally. Then there is a morphism from `M`
-- to `M'` whose value at every section of `M` is related to this section.
private theorem exists_hom_of_relation (R : ∀ W : X.Opens, Γ(M, W) → Γ(M', W) → Prop)
    (res : ∀ {V W : X.Opens} (i : V ⟶ W) (m : Γ(M, W)) (m' : Γ(M', W)), R W m m' →
      R V (M.presheaf.map i.op m) (M'.presheaf.map i.op m'))
    (uniq : ∀ (W : X.Opens) (m : Γ(M, W)) (m₁ m₂ : Γ(M', W)), R W m m₁ → R W m m₂ → m₁ = m₂)
    (add : ∀ (W : X.Opens) (m₁ m₂ : Γ(M, W)) (n₁ n₂ : Γ(M', W)), R W m₁ n₁ → R W m₂ n₂ →
      R W (m₁ + m₂) (n₁ + n₂))
    (smul : ∀ (W : X.Opens) (a : Γ(X, W)) (m : Γ(M, W)) (n : Γ(M', W)), R W m n →
      R W (a • m) (a • n))
    (loc : ∀ (W : X.Opens) (m : Γ(M, W)), ∀ x ∈ W, ∃ (V : X.Opens) (i : V ⟶ W), x ∈ V ∧
      ∃ m', R V (M.presheaf.map i.op m) m')
    (glue : ∀ (W : X.Opens) (m : Γ(M, W)) (m' : Γ(M', W)),
      (∀ x ∈ W, ∃ (V : X.Opens) (i : V ⟶ W), x ∈ V ∧
        R V (M.presheaf.map i.op m) (M'.presheaf.map i.op m')) → R W m m') :
    ∃ φ : M ⟶ M', ∀ (W : X.Opens) (m : Γ(M, W)), R W m (φ.app W m) := by
  have ex (W : X.Opens) (m : Γ(M, W)) : ∃ m', R W m m' := by
    choose V i hx s hs using fun x : W ↦ loc W m x.1 x.2
    obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M'.presheaf, M'.isSheaf⟩ V W i
      (fun x hxW ↦ Opens.mem_iSup.2 ⟨⟨x, hxW⟩, hx ⟨x, hxW⟩⟩) s (by
        intro x y
        refine uniq (V x ⊓ V y) (M.presheaf.map (homOfLE inf_le_left ≫ i x).op m) _ _ ?_ ?_
        · have h := res (homOfLE (inf_le_left : V x ⊓ V y ≤ V x)) _ _ (hs x)
          rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at h
        · have h := res (homOfLE (inf_le_right : V x ⊓ V y ≤ V y)) _ _ (hs y)
          rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at h)
    refine ⟨t, glue W m t fun x hxW ↦ ⟨V ⟨x, hxW⟩, i ⟨x, hxW⟩, hx ⟨x, hxW⟩, ?_⟩⟩
    have h := ht ⟨x, hxW⟩
    change M'.presheaf.map (i ⟨x, hxW⟩).op t = s ⟨x, hxW⟩ at h
    rw [h]
    exact hs _
  choose g hg using ex
  let φ₀ : M.presheaf ⟶ M'.presheaf :=
    { app := fun W ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (g W.unop) fun a b ↦
        uniq _ _ _ _ (hg _ _) (add _ _ _ _ _ (hg _ a) (hg _ b)))
      naturality := fun W V i ↦ by
        ext m
        exact uniq V.unop _ _ _ (hg _ _) (res i.unop m _ (hg _ m)) }
  exact ⟨⟨PresheafOfModules.homMk (M₁ := M.val) (M₂ := M'.val) φ₀ fun W a m ↦
    uniq W.unop _ _ _ (hg _ _) (smul W.unop a m _ (hg _ m))⟩, fun W m ↦ hg W m⟩

theorem exists_germ_eq_smul {V : X.Opens} {l : Γ(M, V)} (hl : IsFrameOn l V) {x : X} (hx : x ∈ V)
    (μ : M.presheaf.stalk x) : ∃ a : X.presheaf.stalk x, μ = a • M.presheaf.germ V x hx l := by
  obtain ⟨a, ha, _⟩ := Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq M l
    (fun _ h m ↦ hl.existsUnique h h m) hx μ
  exact ⟨a, ha.symm⟩

theorem smul_germ_injective {V : X.Opens} {l : Γ(M, V)} (hl : IsFrameOn l V) {x : X} (hx : x ∈ V)
    {a b : X.presheaf.stalk x} (h : a • M.presheaf.germ V x hx l = b • M.presheaf.germ V x hx l) :
    a = b :=
  (Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq M l
    (fun _ h m ↦ hl.existsUnique h h m) hx _).unique h rfl

private theorem inv_app_hom_app (e : M ≅ M') (U : X.Opens) (s : Γ(M, U)) :
    e.inv.app U (e.hom.app U s) = s :=
  congrArg (fun φ : M ⟶ M ↦ φ.app U s) e.hom_inv_id

end Relation

variable {X : Scheme.{0}} {L M P Q : X.Modules} {n : ℕ}

/-! ### Tensor powers of sections -/

private theorem isFrameOn_tensorSectionAt {U : X.Opens} {s : Γ(L, U)} {t : Γ(M, U)}
    (hs : IsFrameOn s U) (ht : IsFrameOn t U) : IsFrameOn (tensorSectionAt L M U s t) U := by
  have h := isFrameOn_iso_app (Scheme.Modules.moduleTensorIso L M).inv (hs.tensorSections ht)
  exact inv_app_hom_app (Scheme.Modules.moduleTensorIso L M) U (tensorSectionAt L M U s t) ▸ h

private theorem isFrameOn_powerSectionAt {U : X.Opens} {s : Γ(L, U)} (hs : IsFrameOn s U) (n : ℕ) :
    IsFrameOn (powerSectionAt L U s n) U := by
  refine Nat.rec (motive := fun k ↦ IsFrameOn (powerSectionAt L U s k) U) ?_
    (fun _ ih ↦ isFrameOn_tensorSectionAt ih hs) n
  intro W i _
  have e : (fun x : Γ(X, W) ↦ x * X.presheaf.map (homOfLE i).op 1) = id := by
    funext x
    simp
  exact e.symm ▸ Function.bijective_id

private theorem powerSectionAt_smul (U : X.Opens) (a : Γ(X, U)) (s : Γ(L, U)) (n : ℕ) :
    powerSectionAt L U (a • s) n = a ^ n • powerSectionAt L U s n := by
  induction n with
  | zero => rw [pow_zero]; exact (one_smul Γ(X, U) (powerSectionAt L U s 0)).symm
  | succ n ih =>
    change tensorSectionAt _ _ U (powerSectionAt L U (a • s) n) (a • s) = _
    rw [ih, pow_succ, mul_smul]
    exact (SheafTensorSections.tensorSection_smul_left X _ _ U (a ^ n) _ (a • s)).trans
      (congrArg (a ^ n • ·) (SheafTensorSections.tensorSection_smul_right X _ _ U a _ s))

private theorem powerSectionAt_map {U V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) (n : ℕ) :
    (power L n).presheaf.map i.op (powerSectionAt L U s n) =
      powerSectionAt L V (L.presheaf.map i.op s) n := by
  induction n with
  | zero => exact map_one (X.presheaf.map i.op).hom
  | succ n ih =>
    exact (SheafTensorSections.tensorSection_restriction X _ _ U V i.le _ s).trans
      (congrArg (fun t ↦ tensorSectionAt _ _ V t (L.presheaf.map i.op s)) ih)

/-! ### Homogeneous maps -/

-- A homogeneous map of degree `n` from a sheaf of modules `L` to a sheaf of modules `Q` on a scheme
-- `X`: over every open subset `U`, a map `φ` from the sections of `L` to those of `Q` with
-- `φ (a • s) = a ^ n • φ s` for every function `a` on `U`, compatible with restriction, and sending
-- every section which is a frame on `U` to a frame on `U`.
structure HomogeneousMap (L Q : X.Modules) (n : ℕ) where
  map : ∀ U : X.Opens, Γ(L, U) → Γ(Q, U)
  smul : ∀ (U : X.Opens) (a : Γ(X, U)) (s : Γ(L, U)), map U (a • s) = a ^ n • map U s
  res : ∀ {U V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)),
    Q.presheaf.map i.op (map U s) = map V (L.presheaf.map i.op s)
  frame : ∀ {U : X.Opens} {s : Γ(L, U)}, IsFrameOn s U → IsFrameOn (map U s) U

namespace HomogeneousMap

-- The `n`-th tensor power of sections, as a homogeneous map of degree `n` from `L` to `L ^ ⊗ n`.
@[expose] def tensorPow (L : X.Modules) (n : ℕ) : HomogeneousMap L (power L n) n where
  map U s := powerSectionAt L U s n
  smul U a s := by exact powerSectionAt_smul U a s n
  res i s := by exact powerSectionAt_map i s n
  frame h := by exact isFrameOn_powerSectionAt h n

-- A homogeneous map followed by an isomorphism of the target.
@[expose] def mapIso (φ : HomogeneousMap L P n) (e : P ≅ Q) : HomogeneousMap L Q n where
  map U s := e.hom.app U (φ.map U s)
  smul U a s := by rw [φ.smul, e.hom.app_smul]
  res i s := by
    rw [← φ.res]
    exact (NatTrans.naturality_apply e.hom.mapPresheaf i.op _).symm
  frame h := by exact isFrameOn_iso_app e.hom (φ.frame h)

-- A homogeneous map preceded by an isomorphism of the source.
@[expose] def precompIso (φ : HomogeneousMap L Q n) (e : M ≅ L) : HomogeneousMap M Q n where
  map U s := φ.map U (e.hom.app U s)
  smul U a s := by rw [e.hom.app_smul, φ.smul]
  res i s := by
    rw [φ.res]
    exact congrArg _ (NatTrans.naturality_apply e.hom.mapPresheaf i.op _).symm
  frame h := φ.frame (by exact isFrameOn_iso_app e.hom h)

-- Let `φ : L → P` and `ψ : M → Q` be homogeneous maps of degree `n`, let `e : L ≅ M` and
-- `e' : P ≅ Q` be isomorphisms of sheaves of modules and let `s` be a section of `L` over an open
-- subset. The two maps correspond to each other on `s` if `e' (φ s) = ψ (e s)`.
def CorrespondsOn (φ : HomogeneousMap L P n) (ψ : HomogeneousMap M Q n) (e : L ≅ M) (e' : P ≅ Q)
    {U : X.Opens} (s : Γ(L, U)) : Prop :=
  e'.hom.app U (φ.map U s) = ψ.map U (e.hom.app U s)

theorem correspondsOn_iff {φ : HomogeneousMap L P n} {ψ : HomogeneousMap M Q n} {e : L ≅ M}
    {e' : P ≅ Q} {U : X.Opens} {s : Γ(L, U)} :
    φ.CorrespondsOn ψ e e' s ↔ e'.hom.app U (φ.map U s) = ψ.map U (e.hom.app U s) :=
  Iff.rfl

theorem germ_smul (φ : HomogeneousMap L P n) {V V' : X.Opens} {x : X} (hx : x ∈ V) (hx' : x ∈ V')
    {l : Γ(L, V)} {s : Γ(L, V')} {a : X.presheaf.stalk x}
    (h : L.presheaf.germ V' x hx' s = a • L.presheaf.germ V x hx l) :
    P.presheaf.germ V' x hx' (φ.map V' s) = a ^ n • P.presheaf.germ V x hx (φ.map V l) := by
  obtain ⟨W, hW, a, rfl⟩ := X.presheaf.exists_germ_eq a
  have hW' : x ∈ W ⊓ V := ⟨hW, hx⟩
  let i₁ : W ⊓ V ⟶ W := homOfLE inf_le_left
  let i₂ : W ⊓ V ⟶ V := homOfLE inf_le_right
  have h1 : L.presheaf.germ V' x hx' s = L.presheaf.germ (W ⊓ V) x hW'
      (X.presheaf.map i₁.op a • L.presheaf.map i₂.op l) := by
    rw [h, Scheme.Modules.germ_smul, X.presheaf.germ_res_apply, L.presheaf.germ_res_apply]
  obtain ⟨T, hT, i, j, hij⟩ := TopCat.Presheaf.germ_eq L.presheaf x hx' hW' _ _ h1
  have h2 := congrArg (φ.map T) hij
  rw [← φ.res, ← φ.res, φ.smul] at h2
  have h3 := congrArg (P.presheaf.germ T x hT) h2
  rw [P.presheaf.germ_res_apply, P.presheaf.germ_res_apply, Scheme.Modules.germ_smul, map_pow,
    X.presheaf.germ_res_apply, ← φ.res, P.presheaf.germ_res_apply] at h3
  exact h3

theorem bijective_smul_germ (φ : HomogeneousMap L Q n) (hL : IsLineBundle L) {U : X.Opens} {x : X}
    (hx : x ∈ U) (s : Γ(L, U))
    (h : Function.Bijective fun a : X.presheaf.stalk x ↦ a • L.presheaf.germ U x hx s) :
    Function.Bijective fun a : X.presheaf.stalk x ↦ a • Q.presheaf.germ U x hx (φ.map U s) := by
  obtain ⟨V, hV, l, hl⟩ := exists_frame hL x
  obtain ⟨b, hb⟩ := exists_germ_eq_smul hl hV (L.presheaf.germ U x hx s)
  obtain ⟨c, hc⟩ := h.2 (L.presheaf.germ V x hV l)
  have hcb : c * b = 1 := smul_germ_injective hl hV (by
    rw [mul_smul, ← hb, one_smul]
    exact hc)
  have hu : b ^ n * c ^ n = 1 := by rw [mul_comm, ← mul_pow, hcb, one_pow]
  have h2 (a : X.presheaf.stalk x) : a • Q.presheaf.germ U x hx (φ.map U s) =
      (a * b ^ n) • Q.presheaf.germ V x hV (φ.map V l) := by
    rw [φ.germ_smul hV hx hb, mul_smul]
  refine ⟨fun a a' haa' ↦ ?_, fun μ ↦ ?_⟩
  · have h3 := congrArg (· * c ^ n)
      (smul_germ_injective (φ.frame hl) hV ((h2 a).symm.trans (haa'.trans (h2 a'))))
    simpa only [mul_assoc, hu, mul_one] using h3
  · obtain ⟨a, ha⟩ := exists_germ_eq_smul (φ.frame hl) hV μ
    refine ⟨a * c ^ n, ?_⟩
    change (a * c ^ n) • Q.presheaf.germ U x hx (φ.map U s) = μ
    rw [h2, mul_assoc, mul_comm (c ^ n), hu, mul_one, ha]

theorem map_ne_zero [IsIntegral X] (φ : HomogeneousMap L Q n) (hL : IsLineBundle L) {U : X.Opens}
    {s : Γ(L, U)} (hs : s ≠ 0) : φ.map U s ≠ 0 := by
  refine fun h ↦ hs (TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ U s 0 fun x hx ↦ ?_)
  obtain ⟨V, hV, l, hl⟩ := exists_frame hL x
  obtain ⟨a, ha⟩ := exists_germ_eq_smul hl hV (L.presheaf.germ U x hx s)
  have h1 := φ.germ_smul hV hx ha
  rw [h, map_zero] at h1
  have h2 : a = 0 := eq_zero_of_pow_eq_zero
    (smul_germ_injective (φ.frame hl) hV (h1.symm.trans (zero_smul _ _).symm))
  refine ha.trans ?_
  rw [h2, zero_smul]
  exact (map_zero _).symm

-- For homogeneous maps `φ` and `ψ` of the same degree from `L` to `P` and `Q`, a section `m` of `P`
-- and a section `m'` of `Q` over `U` have the same coordinates if at every point of `U` their germs
-- are the same multiples of the germs of `φ l` and `ψ l`, for every frame `l` of `L` near this
-- point.
private def SameCoordinates (φ : HomogeneousMap L P n) (ψ : HomogeneousMap L Q n) (U : X.Opens)
    (m : Γ(P, U)) (m' : Γ(Q, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U) (V : X.Opens) (hV : x ∈ V) (l : Γ(L, V)), IsFrameOn l V →
    ∃ a : X.presheaf.stalk x,
      P.presheaf.germ U x hx m = a • P.presheaf.germ V x hV (φ.map V l) ∧
        Q.presheaf.germ U x hx m' = a • Q.presheaf.germ V x hV (ψ.map V l)

private theorem exists_hom (hL : IsLineBundle L) (φ : HomogeneousMap L P n)
    (ψ : HomogeneousMap L Q n) :
    ∃ e : P ⟶ Q, ∀ (U : X.Opens) (m : Γ(P, U)), φ.SameCoordinates ψ U m (e.app U m) := by
  refine exists_hom_of_relation (φ.SameCoordinates ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · intro V W i m m' h x hx V' hV l hl
    rw [P.presheaf.germ_res_apply, Q.presheaf.germ_res_apply]
    exact h x (i.le hx) V' hV l hl
  · intro W m m₁ m₂ h₁ h₂
    refine TopCat.Presheaf.section_ext ⟨Q.presheaf, Q.isSheaf⟩ W _ _ fun x hx ↦ ?_
    obtain ⟨V, hV, l, hl⟩ := exists_frame hL x
    obtain ⟨a, ha, ha'⟩ := h₁ x hx V hV l hl
    obtain ⟨b, hb, hb'⟩ := h₂ x hx V hV l hl
    have hab : a = b := smul_germ_injective (φ.frame hl) hV (ha.symm.trans hb)
    exact ha'.trans ((congrArg (· • _) hab).trans hb'.symm)
  · intro W m₁ m₂ n₁ n₂ h₁ h₂ x hx V hV l hl
    obtain ⟨a, ha, ha'⟩ := h₁ x hx V hV l hl
    obtain ⟨b, hb, hb'⟩ := h₂ x hx V hV l hl
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul], by rw [map_add, ha', hb', add_smul]⟩
  · intro W c m m' h x hx V hV l hl
    obtain ⟨a, ha, ha'⟩ := h x hx V hV l hl
    exact ⟨X.presheaf.germ W x hx c * a, by rw [Scheme.Modules.germ_smul, ha, mul_smul],
      by rw [Scheme.Modules.germ_smul, ha', mul_smul]⟩
  · intro W m x hx
    obtain ⟨V, hV, l, hl⟩ := exists_frame hL x
    obtain ⟨a, ha, _⟩ := (φ.frame hl).existsUnique (W := V ⊓ W) inf_le_left inf_le_left
      (P.presheaf.map (homOfLE inf_le_right).op m)
    refine ⟨V ⊓ W, homOfLE inf_le_right, ⟨hV, hx⟩,
      a • Q.presheaf.map (homOfLE inf_le_left).op (ψ.map V l), ?_⟩
    intro y hy V' hV' l' hl'
    obtain ⟨u, hu⟩ := exists_germ_eq_smul hl' hV' (L.presheaf.germ V y hy.1 l)
    refine ⟨X.presheaf.germ _ y hy a * u ^ n, ?_, ?_⟩
    · rw [← ha, Scheme.Modules.germ_smul, P.presheaf.germ_res_apply, φ.germ_smul hV' hy.1 hu,
        mul_smul]
    · rw [Scheme.Modules.germ_smul, Q.presheaf.germ_res_apply, ψ.germ_smul hV' hy.1 hu, mul_smul]
  · intro W m m' h x hx V hV l hl
    obtain ⟨T, i, hT, hR⟩ := h x hx
    obtain ⟨a, ha, ha'⟩ := hR x hT V hV l hl
    rw [P.presheaf.germ_res_apply] at ha
    rw [Q.presheaf.germ_res_apply] at ha'
    exact ⟨a, ha, ha'⟩

end HomogeneousMap

-- Let `φ` and `ψ` be homogeneous maps of the same degree from a line bundle `L` on a scheme to
-- sheaves of modules `P` and `Q`. Then there is an isomorphism `P ≅ Q` sending `φ s` to `ψ s` for
-- every section `s` of `L` over every open subset.
theorem exists_iso_of_homogeneousMaps (hL : IsLineBundle L) (φ : HomogeneousMap L P n)
    (ψ : HomogeneousMap L Q n) :
    ∃ e : P ≅ Q, ∀ (U : X.Opens) (s : Γ(L, U)), e.hom.app U (φ.map U s) = ψ.map U s := by
  obtain ⟨e, he⟩ := φ.exists_hom hL ψ
  obtain ⟨e', he'⟩ := ψ.exists_hom hL φ
  have key {P Q : X.Modules} (φ : HomogeneousMap L P n) (ψ : HomogeneousMap L Q n) (e : P ⟶ Q)
      (e' : Q ⟶ P) (he : ∀ U m, φ.SameCoordinates ψ U m (e.app U m))
      (he' : ∀ U m, ψ.SameCoordinates φ U m (e'.app U m)) : e ≫ e' = 𝟙 P := by
    ext U m
    refine TopCat.Presheaf.section_ext ⟨P.presheaf, P.isSheaf⟩ U _ _ fun x hx ↦ ?_
    obtain ⟨V, hV, l, hl⟩ := exists_frame hL x
    obtain ⟨a, ha, ha'⟩ := he U m x hx V hV l hl
    obtain ⟨b, hb, hb'⟩ := he' U (e.app U m) x hx V hV l hl
    have hab : a = b := smul_germ_injective (ψ.frame hl) hV (ha'.symm.trans hb)
    exact hb'.trans ((congrArg (· • _) hab.symm).trans ha.symm)
  refine ⟨⟨e, e', key φ ψ e e' he he', key ψ φ e' e he' he⟩, fun U s ↦ ?_⟩
  refine TopCat.Presheaf.section_ext ⟨Q.presheaf, Q.isSheaf⟩ U _ _ fun x hx ↦ ?_
  obtain ⟨V, hV, l, hl⟩ := exists_frame hL x
  obtain ⟨a, ha, ha'⟩ := he U (φ.map U s) x hx V hV l hl
  obtain ⟨b, hb⟩ := exists_germ_eq_smul hl hV (L.presheaf.germ U x hx s)
  have hab : a = b ^ n :=
    smul_germ_injective (φ.frame hl) hV (ha.symm.trans (φ.germ_smul hV hx hb))
  exact ha'.trans ((congrArg (· • _) hab).trans (ψ.germ_smul hV hx hb).symm)

-- For a line bundle `L` on a scheme and natural numbers `d` and `r` there is an isomorphism
-- `(L ^ ⊗ d) ^ ⊗ r ≅ (L ^ ⊗ r) ^ ⊗ d` sending `(s ^ ⊗ d) ^ ⊗ r` to `(s ^ ⊗ r) ^ ⊗ d` for every
-- section `s` of `L` over every open subset.
theorem exists_iso_power_power (hL : IsLineBundle L) (d r : ℕ) :
    ∃ e : power (power L d) r ≅ power (power L r) d, ∀ (U : X.Opens) (s : Γ(L, U)),
      e.hom.app U (powerSectionAt _ U (powerSectionAt L U s d) r) =
        powerSectionAt _ U (powerSectionAt L U s r) d := by
  let t (L : X.Modules) (n : ℕ) := HomogeneousMap.tensorPow L n
  let ψ (d r : ℕ) : HomogeneousMap L (power (power L d) r) (d * r) :=
    { map := fun U s ↦ (t _ r).map U ((t L d).map U s)
      smul := fun U a s ↦ by rw [(t L d).smul, (t _ r).smul, pow_mul]
      res := fun i s ↦ by rw [(t _ r).res, (t L d).res]
      frame := fun h ↦ (t _ r).frame ((t L d).frame h) }
  exact exists_iso_of_homogeneousMaps hL (ψ d r)
    { ψ r d with smul := fun U a s ↦ by rw [mul_comm d r]; exact (ψ r d).smul U a s }

/-! ### Pullbacks -/

section Pullback

variable {Y : Scheme.{0}} (f : Y ⟶ X)

-- Let `f : Y ⟶ X` be a morphism of schemes, `L` a sheaf of modules on `X` and `n` a natural number.
-- There is an isomorphism `f^* (L ^ ⊗ n) ≅ (f^* L) ^ ⊗ n` which sends the pullback of `s ^ ⊗ n` to
-- the `n`-th tensor power of the pullback of `s`, for every section `s` of `L` over an open subset
-- `U` and every open subset of `f⁻¹ U`.
theorem exists_pullback_power (L : X.Modules) (n : ℕ) :
    ∃ e : (Scheme.Modules.pullback f).obj (power L n) ≅
      power ((Scheme.Modules.pullback f).obj L) n,
      ∀ (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(L, U)),
        e.hom.app W (localPullbackOn f (power L n) U W h (powerSectionAt L U s n)) =
          powerSectionAt _ W (localPullbackOn f L U W h s) n := by
  induction n with
  | zero =>
    exact ⟨pullbackStructureModuleIso f, fun U W h s ↦
      (unit_localPullbackOn f h (1 : Γ(X, U))).trans (map_one (f.appLE U W h).hom)⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(nativePullbackTensor f).comparison (power L n) L ≪≫
      NativeTensorComparisons.tensorIso e (Iso.refl _), fun U W h s ↦ ?_⟩
    have h1 := (nativePullbackTensor f).local_normalization (power L n) L U W h
      (powerSectionAt L U s n) s
    refine (congrArg ((NativeTensorComparisons.tensorIso e (Iso.refl _)).hom.app W) h1).trans ?_
    refine (SheafTensorSections.tensorMap_tensorSection Y _ _ W e.hom (𝟙 _) _ _).trans ?_
    exact congrArg (fun z ↦ tensorSectionAt _ _ W z (localPullbackOn f L U W h s)) (he U W h s)

private theorem exists_pullback (φ : HomogeneousMap L Q n) (hL : IsLineBundle L) :
    ∃ ψ : HomogeneousMap ((Scheme.Modules.pullback f).obj L) ((Scheme.Modules.pullback f).obj Q) n,
      ∀ (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(L, U)),
        ψ.map W (localPullbackOn f L U W h s) = localPullbackOn f Q U W h (φ.map U s) := by
  obtain ⟨e, he⟩ := exists_iso_of_homogeneousMaps hL (.tensorPow L n) φ
  obtain ⟨e', he'⟩ := exists_pullback_power f L n
  refine ⟨((HomogeneousMap.tensorPow _ n).mapIso e'.symm).mapIso
    ((Scheme.Modules.pullback f).mapIso e), fun U W h s ↦ ?_⟩
  have h1 : e'.inv.app W (powerSectionAt _ W (localPullbackOn f L U W h s) n) =
      localPullbackOn f (power L n) U W h (powerSectionAt L U s n) := by
    rw [← he', inv_app_hom_app]
  refine (congrArg (((Scheme.Modules.pullback f).map e.hom).app W) h1).trans ?_
  exact (map_localPullbackOn f h e.hom _).trans (congrArg _ (he U s))

-- The pullback along a morphism of schemes `f` of a homogeneous map `φ` of degree `n` from a line
-- bundle `L` to a sheaf of modules `Q`: a homogeneous map of degree `n` from `f^* L` to `f^* Q`
-- sending the pullback of `s` to the pullback of `φ s` for every section `s` of `L` over an open
-- subset.
def HomogeneousMap.pullback (φ : HomogeneousMap L Q n) (hL : IsLineBundle L) :
    HomogeneousMap ((Scheme.Modules.pullback f).obj L) ((Scheme.Modules.pullback f).obj Q) n :=
  (exists_pullback f φ hL).choose

theorem HomogeneousMap.pullback_map (φ : HomogeneousMap L Q n) (hL : IsLineBundle L) (U : X.Opens)
    (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    (φ.pullback f hL).map W (localPullbackOn f L U W h s) =
      localPullbackOn f Q U W h (φ.map U s) :=
  (exists_pullback f φ hL).choose_spec U W h s

-- For a commutative square of schemes `a ≫ u = w ≫ f` and a sheaf of modules `M` on the last
-- scheme, the canonical isomorphism from `a^* (u^* M)` to `w^* (f^* M)`.
@[expose] def squareIso {T Z : Scheme.{0}} (M : X.Modules) {a : T ⟶ Z} {u : Z ⟶ X} {w : T ⟶ Y}
    {f : Y ⟶ X} (e : a ≫ u = w ≫ f) :
    (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback u).obj M) ≅
      (Scheme.Modules.pullback w).obj ((Scheme.Modules.pullback f).obj M) :=
  (Scheme.Modules.pullbackComp a u).app M ≪≫
    eqToIso (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) e) ≪≫
      ((Scheme.Modules.pullbackComp w f).app M).symm

private theorem eqToHom_localPullbackOn {f f' : Y ⟶ X} (e : f = f') {U : X.Opens} {W : Y.Opens}
    (h : W ≤ f ⁻¹ᵁ U) (h' : W ≤ f' ⁻¹ᵁ U) (s : Γ(M, U)) :
    (eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) e)).app W
      (localPullbackOn f M U W h s) = localPullbackOn f' M U W h' s := by
  subst e
  rfl

theorem squareIso_localPullbackOn {T Z : Scheme.{0}} {a : T ⟶ Z} {u : Z ⟶ X} {w : T ⟶ Y}
    {f : Y ⟶ X} (e : a ≫ u = w ≫ f) {U : X.Opens} {V : Z.Opens} {W : Y.Opens} {S : T.Opens}
    (hV : V ≤ u ⁻¹ᵁ U) (hS : S ≤ a ⁻¹ᵁ V) (hW : W ≤ f ⁻¹ᵁ U) (hS' : S ≤ w ⁻¹ᵁ W) (s : Γ(M, U)) :
    (squareIso M e).hom.app S (localPullbackOn a _ V S hS (localPullbackOn u M U V hV s)) =
      localPullbackOn w _ W S hS' (localPullbackOn f M U W hW s) :=
  (congrArg (((Scheme.Modules.pullbackComp w f).inv.app M).app S)
    ((congrArg _ (comp_hom_localPullbackOn u hV a hS s)).trans
      (eqToHom_localPullbackOn e _ (fun _ hx ↦ hW (hS' hx)) s))).trans
        (comp_inv_localPullbackOn f hW w hS' s)

theorem germ_localPullbackOn {U V : X.Opens} {y : Y} (hU : f y ∈ U) (hV : f y ∈ V) {s : Γ(L, U)}
    {l : Γ(L, V)} {a : X.presheaf.stalk (f y)}
    (h : L.presheaf.germ U _ hU s = a • L.presheaf.germ V _ hV l) :
    ((Scheme.Modules.pullback f).obj L).presheaf.germ (f ⁻¹ᵁ U) y hU
      (localPullbackOn f L U _ le_rfl s) = f.stalkMap y a •
        ((Scheme.Modules.pullback f).obj L).presheaf.germ (f ⁻¹ᵁ V) y hV
          (localPullbackOn f L V _ le_rfl l) := by
  rw [localPullbackOn_self, localPullbackOn_self]
  exact (Scheme.Modules.stalkMap_smul_germ_localPullback f L y hV hU l s a h.symm).symm

end Pullback

end MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
