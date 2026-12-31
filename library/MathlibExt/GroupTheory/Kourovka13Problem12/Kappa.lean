/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Reduction
public import MathlibExt.GroupTheory.HyperbolicGroup
public import MathlibExt.GroupTheory.Kourovka13Problem12.FiniteTree
import MathlibExt.GroupTheory.Kourovka13Problem12.BlowUp
import MathlibExt.GroupTheory.Kourovka13Problem12.Hull
import MathlibExt.GroupTheory.Kourovka13Problem12.VertexHyperbolic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A complexity which drops at the vertex groups of a splitting over finite groups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction SimpleGraph CerednikDrinfeld.Mumford

universe u

/- Chains of `n` successive passages to vertex stabilizers of actions without inversions on trees
with finite edge stabilizers and without global fixed vertices. -/
def SplitChain : ℕ → ∀ (V : Type u) [Group V], Prop
  | 0, _, _ => True
  | n + 1, V, _ => ∃ (X : Type u) (_ : MulAction V X) (T : SimpleGraph X) (_ : GraphAction V T),
      T.IsTree ∧ (∀ x : X, ∃ g : V, g • x ≠ x) ∧
        (∀ x y : X, T.Adj x y → ∀ g : V, g • x = y → g • y ≠ x) ∧
        (∀ x y : X, T.Adj x y → Finite (stabilizer V x ⊓ stabilizer V y : Subgroup V)) ∧
        ∃ x : X, SplitChain n (stabilizer V x)

/- The largest length of a chain of successive vertex stabilizers. -/
noncomputable def splitComplexity (V : Type u) [Group V] : ℕ := sSup {n | SplitChain n V}

/- Splitting over a finite group means that there is a chain of length one. -/
private theorem splitsOverFinite_iff_chain (V : Type u) [Group V] :
    SplitsOverFinite V ↔ SplitChain 1 V := by
  constructor
  · rintro ⟨X, i, T, j, hT, h₁, h₂, h₃⟩
    obtain ⟨x⟩ := hT.connected.nonempty
    exact ⟨X, i, T, j, hT, h₁, h₂, h₃, x, trivial⟩
  · rintro ⟨X, i, T, j, hT, h₁, h₂, h₃, -⟩
    exact ⟨X, i, T, j, hT, h₁, h₂, h₃⟩

/- Chains of vertex stabilizers are transported along isomorphisms. -/
private theorem SplitChain.congr {n : ℕ} : ∀ {V W : Type u} [Group V] [Group W] (_ : V ≃* W),
    SplitChain n V → SplitChain n W := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rintro V W _ _ e ⟨X, i, T, j, hT, h₁, h₂, h₃, x, hx⟩
    let i' : MulAction W X := MulAction.compHom X e.symm.toMonoidHom
    let j' : GraphAction W T := ⟨fun h => GraphAction.smul_adj (e.symm h)⟩
    have es (y : X) : stabilizer V y ≃* stabilizer W y :=
      { toFun g := ⟨e g.val, by
          change e.symm (e g.val) • y = y
          rw [e.symm_apply_apply]; exact g.property⟩
        invFun h := ⟨e.symm h.val, h.property⟩
        left_inv g := Subtype.ext (e.symm_apply_apply _)
        right_inv h := Subtype.ext (e.apply_symm_apply _)
        map_mul' g h := Subtype.ext (map_mul e _ _) }
    refine ⟨X, i', T, j', hT, fun y => ?_, fun y z h g => h₂ y z h (e.symm g), fun y z h => ?_, x,
      ih (es x) hx⟩
    · obtain ⟨g, hg⟩ := h₁ y
      exact ⟨e g, by change e.symm (e g) • y ≠ y; rwa [e.symm_apply_apply]⟩
    · have := h₃ y z h
      exact Finite.of_injective (fun g : (stabilizer W y ⊓ stabilizer W z : Subgroup W) =>
        (⟨e.symm g.val, g.property⟩ : (stabilizer V y ⊓ stabilizer V z : Subgroup V)))
        fun a b h => Subtype.ext (e.symm.injective (congrArg Subtype.val h))

/- Splitting over a finite group is invariant under isomorphisms. -/
theorem SplitsOverFinite.congr {V W : Type u} [Group V] [Group W] (e : V ≃* W)
    (h : SplitsOverFinite V) : SplitsOverFinite W := by
  rw [splitsOverFinite_iff_chain] at h ⊢
  exact h.congr e

/- A group with a nontrivial chain of vertex stabilizers is infinite. -/
private theorem SplitChain.infinite {n : ℕ} {V : Type u} [Group V] (h : SplitChain (n + 1) V) :
    Infinite V := by
  obtain ⟨X, _, T, _, hT, h₁, h₂, -⟩ := h
  by_contra hf
  have := not_infinite_iff_finite.mp hf
  obtain ⟨x, hx⟩ := exists_fixed_vertex hT V h₂
  obtain ⟨g, hg⟩ := h₁ x
  exact hg (hx g)

/- The stabilizer of an oriented edge is the intersection of the stabilizers of its ends. -/
theorem stabilizer_dart {V X : Type*} [Group V] [MulAction V X] {T : SimpleGraph X}
    [GraphAction V T] (d : T.Dart) :
    stabilizer V d = stabilizer V d.fst ⊓ stabilizer V d.snd := by
  ext g
  exact ⟨fun h => ⟨congrArg (fun d : T.Dart => d.fst) h, congrArg (fun d : T.Dart => d.snd) h⟩,
    fun h => Dart.ext _ _ (Prod.ext h.1 h.2)⟩

/- For a finitely generated group acting on a tree without inversions and with finite edge
stabilizers, every vertex lies in the image of an injective equivariant map from a cocompact tree of
the same kind. -/
theorem exists_finiteTree {V X : Type u} [Group V] [hV : Group.FG V] [MulAction V X]
    {T : SimpleGraph X} [GraphAction V T] (hT : T.IsTree)
    (h₂ : ∀ x y : X, T.Adj x y → ∀ g : V, g • x = y → g • y ≠ x)
    (h₃ : ∀ x y : X, T.Adj x y → Finite (stabilizer V x ⊓ stabilizer V y : Subgroup V)) (x : X) :
    ∃ (K : FiniteTree V) (i : K.X → X), Function.Injective i ∧
      (∀ (g : V) (y : K.X), i (g • y) = g • i y) ∧ x ∈ Set.range i := by
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp hV
  obtain ⟨W, T', act, hT', hx, ha, hf, hf'⟩ := exists_cocompact_subtree hT S hS x
  refine ⟨⟨W, T', hT', ?_, ?_, hf, hf'⟩, Subtype.val, Subtype.val_injective, fun _ _ => rfl,
    ⟨x, hx⟩, rfl⟩
  · intro a b h g hg hg'
    exact h₂ a.val b.val (ha a b h) g (congrArg Subtype.val hg) (congrArg Subtype.val hg')
  · intro d
    have := h₃ d.fst.val d.snd.val (ha _ _ d.adj)
    rw [stabilizer_dart]
    exact Finite.of_injective (fun g : (stabilizer V d.fst ⊓ stabilizer V d.snd : Subgroup V) =>
      (⟨g.val, congrArg Subtype.val g.property.1, congrArg Subtype.val g.property.2⟩ :
        (stabilizer V d.fst.val ⊓ stabilizer V d.snd.val : Subgroup V)))
      fun a b h => Subtype.ext (show a.val = b.val from congrArg
        (fun t : (stabilizer V d.fst.val ⊓ stabilizer V d.snd.val : Subgroup V) => t.val) h)

/- Along a chain of vertex stabilizers the number `kappa` of a suitable tree increases. -/
private theorem exists_kappa_ge (M n : ℕ) : ∀ (V : Type u) [Group V], Group.IsHyperbolic V →
    (∀ F : Subgroup V, Finite F → Nat.card F ≤ M) → SplitChain (n + 1) V →
    ∃ K : FiniteTree V, (n : ℝ) * (1 / (2 * M : ℝ)) ≤ K.kappa := by
  classical
  induction n with
  | zero =>
    intro V _ _ _ h
    have := h.infinite
    refine ⟨.point V, ?_⟩
    rw [FiniteTree.kappa_point, Nat.card_eq_zero_of_infinite]
    simp
  | succ n ih =>
    intro V _ hV hM ⟨X, i, T, j, hT, h₁, h₂, h₃, x, hx⟩
    have : Group.FG V := hV.fg
    have hi := hx.infinite
    have hh : Group.IsHyperbolic (stabilizer V x) :=
      hyperbolic_vertex_stabilizer hV hT (fun s t h => by have := h₃ s t h; infer_instance) x
    obtain ⟨K, hK⟩ := ih (stabilizer V x) hh (fun F hF => by
      have hc := Subgroup.card_map_of_injective (K := F) (stabilizer V x).subtype_injective
      rw [← hc]
      exact hM _ (Set.Finite.to_subtype ((Set.toFinite (F : Set (stabilizer V x))).image _))) hx
    obtain ⟨L, f, hf, hfm, x₀, rfl⟩ := exists_finiteTree hT h₂ h₃ x
    have hst (y : L.X) : stabilizer V (f y) = stabilizer V y := by
      ext g
      rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hfm, hf.eq_iff]
    have hi' : Infinite (stabilizer V x₀) := by rw [← hst]; exact hi
    have hL := L.kappa_pos (M := M) (fun d => hM _ (L.finite_edge d)) x₀ hi' (by
      obtain ⟨g, hg⟩ := h₁ (f x₀)
      exact ⟨g, fun h => hg (by rw [← hfm, h])⟩)
    let ω₀ : orbitRel.Quotient V L.X := Quotient.mk'' x₀
    have hex (ω : orbitRel.Quotient V L.X) : ∃ N : FiniteTree (stabilizer V ω.out),
        (if ω = ω₀ then (n : ℝ) * (1 / (2 * M : ℝ)) else 0) ≤
          (Nat.card (stabilizer V ω.out) : ℝ)⁻¹ + N.kappa := by
      split_ifs with h
      · subst h
        obtain ⟨g, hg⟩ : orbitRel V L.X ω₀.out x₀ := Quotient.exact (Quotient.out_eq ω₀)
        have hg' : g • x₀ = ω₀.out := hg
        have hs : stabilizer V ω₀.out = (stabilizer V x₀).map (MulAut.conj g).toMonoidHom := by
          rw [← hg', stabilizer_smul_eq_stabilizer_map_conj]
        let e : stabilizer V (f x₀) ≃* stabilizer V ω₀.out :=
          ((MulEquiv.subgroupCongr (hst x₀)).trans
            ((stabilizer V x₀).equivMapOfInjective _ (MulAut.conj g).injective)).trans
              (MulEquiv.subgroupCongr hs.symm)
        refine ⟨K.map e, ?_⟩
        rw [FiniteTree.kappa_map]
        have : (0 : ℝ) ≤ (Nat.card (stabilizer V ω₀.out) : ℝ)⁻¹ := by positivity
        linarith
      · exact ⟨.point _, by rw [FiniteTree.kappa_point]; simp⟩
    choose N hN using hex
    obtain ⟨T', -, -, -, -, -, -, hk⟩ := L.exists_blowup N
    refine ⟨T', ?_⟩
    let _ := Fintype.ofFinite (orbitRel.Quotient V L.X)
    rw [hk, weight, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, add_assoc,
      ← Finset.sum_add_distrib]
    have hs := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hN ω
    rw [Finset.sum_ite_eq' Finset.univ ω₀, ite_eq_left (Finset.mem_univ _)] at hs
    push_cast
    linarith

/- Lengths of chains of vertex stabilizers are bounded for a hyperbolic group. -/
private theorem bddAbove_splitChain {G : Type u} [Group G] (hG : Group.IsHyperbolic G) :
    BddAbove {n | SplitChain n G} := by
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp hG.fg
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, 0 < M ∧ ∀ F : Subgroup G, Finite F → Nat.card F ≤ M := by
    obtain ⟨ι, hι, P, δ, hδ⟩ := id hG
    obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
    exact ⟨_, Nat.lt_succ_self 0 |>.trans_le (Nat.succ_le_succ (Nat.zero_le _)),
      fun F hF => (finite_subgroup_bound P hδ hc F).trans (Nat.le_succ _)⟩
  refine ⟨2 * M * S.card + 1, ?_⟩
  rintro (_ | n) hn
  · exact Nat.zero_le _
  obtain ⟨K, hK⟩ := exists_kappa_ge M n G hG hM hn
  have h := hK.trans (K.kappa_le S hS)
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
  rw [mul_one_div, div_le_iff₀ (by positivity)] at h
  have h' : n ≤ S.card * (2 * M) := by exact_mod_cast h
  have : S.card * (2 * M) = 2 * M * S.card := by ring
  omega

/- The complexity of a hyperbolic group drops at every vertex stabilizer of an action without
inversions on a tree with finite edge stabilizers and without a global fixed vertex. -/
theorem splitComplexity_lt {G X : Type u} [Group G] (hG : Group.IsHyperbolic G) [MulAction G X]
    {T : SimpleGraph X} [GraphAction G T] (hT : T.IsTree) (h₁ : ∀ x : X, ∃ g : G, g • x ≠ x)
    (h₂ : ∀ x y : X, T.Adj x y → ∀ g : G, g • x = y → g • y ≠ x)
    (h₃ : ∀ x y : X, T.Adj x y → Finite (stabilizer G x ⊓ stabilizer G y : Subgroup G)) (x : X) :
    splitComplexity (stabilizer G x) < splitComplexity G := by
  have hh : Group.IsHyperbolic (stabilizer G x) :=
    hyperbolic_vertex_stabilizer hG hT (fun s t h => by have := h₃ s t h; infer_instance) x
  have hm : SplitChain (splitComplexity (stabilizer G x)) (stabilizer G x) :=
    Nat.sSup_mem ⟨0, trivial⟩ (bddAbove_splitChain hh)
  exact Nat.lt_of_succ_le (le_csSup (bddAbove_splitChain hG)
    (show SplitChain (_ + 1) G from
      ⟨X, inferInstance, T, inferInstance, hT, h₁, h₂, h₃, x, hm⟩))

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
