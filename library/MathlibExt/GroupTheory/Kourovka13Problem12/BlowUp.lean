/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.FiniteTree
public import MathlibExt.GroupTheory.Kourovka13Problem12.Induced
public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeOfTrees
import MathlibExt.GroupTheory.Kourovka13Problem12.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-!
# Replacing the vertices of a tree by trees
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction SimpleGraph CerednikDrinfeld.Mumford

universe u

/- Equivariant maps exist when stabilizers fit. -/
theorem exists_equivariant {G A B C : Type*} [Group G] [MulAction G A] [MulAction G B]
    [MulAction G C] (o : A → C) (ho : ∀ (g : G) a, o (g • a) = g • o a) (π : B → C)
    (hπ : ∀ (g : G) b, π (g • b) = g • π b)
    (h : ∀ a, ∃ b, π b = o a ∧ stabilizer G a ≤ stabilizer G b) :
    ∃ f : A → B, (∀ (g : G) a, f (g • a) = g • f a) ∧ ∀ a, π (f a) = o a := by
  choose b hb hs using h
  have hγ (a : A) : ∃ g : G, g • (Quotient.mk'' a : orbitRel.Quotient G A).out = a :=
    (orbitRel G A).symm (Quotient.exact (Quotient.out_eq _))
  choose γ hγ using hγ
  refine ⟨fun a => γ a • b (Quotient.mk'' a : orbitRel.Quotient G A).out,
    fun g a => ?_, fun a => ?_⟩
  · have hq : (Quotient.mk'' (g • a) : orbitRel.Quotient G A) = Quotient.mk'' a :=
      Quotient.sound ⟨g, rfl⟩
    have h₁ := hγ (g • a)
    beta_reduce
    rw [hq] at h₁ ⊢
    have hm : (γ (g • a))⁻¹ * (g * γ a) ∈
        stabilizer G (Quotient.mk'' a : orbitRel.Quotient G A).out := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, hγ, h₁]
    have h₂ := hs _ hm
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul] at h₂
    exact h₂.symm
  · beta_reduce
    rw [hπ, hb, ← ho, hγ]

namespace FiniteTree

variable {G : Type u} [Group G] (T : FiniteTree G)
  (K : ∀ ω : orbitRel.Quotient G T.X, FiniteTree (stabilizer G ω.out))

/- The vertices of the trees placed over the vertices of `T`. -/
private abbrev Total := Σ ω : orbitRel.Quotient G T.X, Ind (stabilizer G ω.out) (K ω).X

variable {T K}

/- The vertex of `T` below a vertex of the blown up tree. -/
private noncomputable def proj (z : T.Total K) : T.X := z.2.coset.out • z.1.out

/- The projection to the original tree is equivariant. -/
private theorem proj_smul (g : G) (z : T.Total K) : proj (g • z) = g • proj z := by
  obtain ⟨ω, q, x⟩ := z
  change (g • q).out • ω.out = g • q.out • ω.out
  have h := Ind.mem_of_smul g q
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul] at h
  exact h.symm

variable (T K)

/- The disjoint union of the trees placed over the vertices. -/
private def forest : SimpleGraph (T.Total K) where
  Adj z z' := ∃ ω q x x', (K ω).T.Adj x x' ∧ z = ⟨ω, ⟨q, x⟩⟩ ∧ z' = ⟨ω, ⟨q, x'⟩⟩
  symm := ⟨by rintro _ _ ⟨ω, q, x, x', h, rfl, rfl⟩; exact ⟨ω, q, x', x, h.symm, rfl, rfl⟩⟩
  loopless := ⟨by
    rintro _ ⟨ω, q, x, x', h, rfl, h'⟩
    have h₁ := eq_of_heq (Sigma.mk.inj h').2
    exact h.ne (congrArg Ind.pt h₁)⟩

/- The group acts on the forest. -/
private instance instGraphActionForest : GraphAction G (T.forest K) := ⟨by
  rintro g _ _ ⟨ω, q, x, x', h, rfl, rfl⟩
  exact ⟨ω, g • q, Ind.coc g q • x, Ind.coc g q • x', GraphAction.smul_adj _ h, rfl, rfl⟩⟩

/- The disjoint union of the trees is a forest. -/
private theorem forest_acyclic : (T.forest K).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro _ _ ⟨ω, q, x, x', h, rfl, rfl⟩
  refine isBridge_of_cut {z | ∃ w ∈ side (K ω).T x x', z = ⟨ω, ⟨q, w⟩⟩} ?_
    ⟨x', mem_side _ _, rfl⟩ ?_
  · rintro ⟨w, hw, h'⟩
    have h₁ : x = w := congrArg Ind.pt (eq_of_heq (Sigma.mk.inj h').2)
    rw [← h₁] at hw
    exact notMem_side (K ω).tree h hw
  · rintro _ _ ⟨ω', q', y, y', hy, rfl, rfl⟩ hne ⟨w, hw, h'⟩
    obtain rfl : ω' = ω := (Sigma.mk.inj h').1
    have h₁ := eq_of_heq (Sigma.mk.inj h').2
    obtain rfl : q' = q := congrArg Ind.coset h₁
    obtain rfl : y = w := congrArg Ind.pt h₁
    refine ⟨y', (side_step hy fun he => hne ?_).mp hw, rfl⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/- Vertices over the same vertex of the original tree are joined in the forest. -/
private theorem forest_reachable (z z' : T.Total K) (h : proj z = proj z') :
    (T.forest K).Reachable z z' := by
  obtain ⟨ω, q, x⟩ := z
  obtain ⟨ω', q', x'⟩ := z'
  have h' : q.out • ω.out = q'.out • ω'.out := h
  obtain rfl : ω = ω' := by
    rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
    refine Quotient.sound ⟨q.out⁻¹ * q'.out, ?_⟩
    change (q.out⁻¹ * q'.out) • ω'.out = ω.out
    rw [mul_smul, ← h', inv_smul_smul]
  obtain rfl : q = q' := by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    apply QuotientGroup.eq.mpr
    rw [mem_stabilizer_iff, mul_smul, ← h', inv_smul_smul]
  let f : (K ω).T →g T.forest K :=
    ⟨fun y => ⟨ω, ⟨q, y⟩⟩, fun {y y'} hy => ⟨ω, q, y, y', hy, rfl, rfl⟩⟩
  exact ((K ω).tree.connected x x').map f

/- Every vertex is moved to its orbit representative by a coset representative. -/
private theorem exists_proj (y : T.X) : ∃ q : G ⧸ stabilizer G (Quotient.mk'' y :
    orbitRel.Quotient G T.X).out, q.out • (Quotient.mk'' y : orbitRel.Quotient G T.X).out = y := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • (Quotient.mk'' y : orbitRel.Quotient G T.X).out = y :=
    (orbitRel G T.X).symm (Quotient.exact (Quotient.out_eq _))
  refine ⟨QuotientGroup.mk g, ?_⟩
  have h : (QuotientGroup.mk g : G ⧸ stabilizer G _).out⁻¹ * g ∈
      stabilizer G (Quotient.mk'' y : orbitRel.Quotient G T.X).out :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hg] at h
  exact h.symm

/- The attaching vertices of the edges of `T`. -/
private theorem exists_attach : ∃ a : T.T.Dart → T.Total K, (∀ (g : G) d, a (g • d) = g • a d) ∧
    ∀ d, proj (a d) = d.fst := by
  refine exists_equivariant (fun d : T.T.Dart => d.fst) (fun _ _ => rfl) proj proj_smul fun d => ?_
  obtain ⟨q, hq⟩ := T.exists_proj d.fst
  let ω : orbitRel.Quotient G T.X := Quotient.mk'' d.fst
  have fix (h : stabilizer G d) : h.val • q = q := by
    rw [Ind.smul_coset, mem_stabilizer_iff, mul_assoc, mul_smul, mul_smul, hq]
    have : h.val • d.fst = d.fst := congrArg (fun d : T.T.Dart => d.fst) h.property
    rw [this, inv_smul_eq_iff, hq]
  let θ : stabilizer G d →* stabilizer G ω.out :=
    MonoidHom.mk' (fun h => Ind.coc h.val q) fun g h => by
      rw [Subgroup.coe_mul, Ind.coc_mul, fix]
  let act : MulAction (stabilizer G d) (K ω).X := MulAction.compHom _ θ
  let gact : GraphAction (stabilizer G d) (K ω).T := ⟨fun h => GraphAction.smul_adj (θ h)⟩
  obtain ⟨x, hx⟩ := exists_fixed_vertex (K ω).tree (stabilizer G d)
    (fun x y h g => (K ω).noinv x y h (θ g))
  refine ⟨⟨ω, ⟨q, x⟩⟩, hq, fun g hg => ?_⟩
  rw [stabilizer_sigma, Ind.mem_stabilizer]
  exact ⟨fix ⟨g, hg⟩, hx ⟨g, hg⟩⟩

/- Oriented edges of the forest in coordinates. -/
private def forestDart : (Σ ω : orbitRel.Quotient G T.X, Ind (stabilizer G ω.out) (K ω).T.Dart) →
    (T.forest K).Dart := fun p =>
  ⟨(⟨p.1, ⟨p.2.coset, p.2.pt.fst⟩⟩, ⟨p.1, ⟨p.2.coset, p.2.pt.snd⟩⟩),
    ⟨p.1, p.2.coset, _, _, p.2.pt.adj, rfl, rfl⟩⟩

/- Oriented edges of the forest are described by coordinates. -/
private theorem forestDart_bijective : Function.Bijective (T.forestDart K) := by
  constructor
  · rintro ⟨ω, q, d⟩ ⟨ω', q', d'⟩ h
    have h₁ : (⟨ω, ⟨q, d.fst⟩⟩ : T.Total K) = ⟨ω', ⟨q', d'.fst⟩⟩ :=
      congrArg (fun e : (T.forest K).Dart => e.fst) h
    have h₂ : (⟨ω, ⟨q, d.snd⟩⟩ : T.Total K) = ⟨ω', ⟨q', d'.snd⟩⟩ :=
      congrArg (fun e : (T.forest K).Dart => e.snd) h
    obtain rfl : ω = ω' := (Sigma.mk.inj h₁).1
    have h₁' := eq_of_heq (Sigma.mk.inj h₁).2
    have h₂' := eq_of_heq (Sigma.mk.inj h₂).2
    obtain rfl : q = q' := congrArg Ind.coset h₁'
    obtain rfl : d = d' :=
      Dart.ext _ _ (Prod.ext (congrArg Ind.pt h₁') (congrArg Ind.pt h₂'))
    rfl
  · rintro ⟨⟨z, z'⟩, h⟩
    obtain ⟨ω, q, x, x', h', hz, hz'⟩ := id h
    exact ⟨⟨ω, ⟨q, ⟨(x, x'), h'⟩⟩⟩, Dart.ext _ _ (Prod.ext hz.symm hz'.symm)⟩

/- The vertices of the blown up tree form finitely many orbits. -/
private theorem finite_total : Finite (orbitRel.Quotient G (T.Total K)) :=
  have (ω : orbitRel.Quotient G T.X) :
      Finite (orbitRel.Quotient G (Ind (stabilizer G ω.out) (K ω).X)) := Ind.finite_orbits
  finite_orbits_sigma

/- The weighted number of vertex orbits of the blown up tree. -/
private theorem weight_total [Fintype (orbitRel.Quotient G T.X)] :
    weight G (T.Total K) = ∑ ω : orbitRel.Quotient G T.X, weight (stabilizer G ω.out) (K ω).X := by
  have (ω : orbitRel.Quotient G T.X) :
      Finite (orbitRel.Quotient G (Ind (stabilizer G ω.out) (K ω).X)) := Ind.finite_orbits
  rw [weight_sigma]
  exact Finset.sum_congr rfl fun ω _ => Ind.weight_eq

/- The oriented edges of the forest form finitely many orbits. -/
private theorem finite_forest : Finite (orbitRel.Quotient G (T.forest K).Dart) :=
  have (ω : orbitRel.Quotient G T.X) :
      Finite (orbitRel.Quotient G (Ind (stabilizer G ω.out) (K ω).T.Dart)) := Ind.finite_orbits
  have := finite_orbits_sigma (G := G)
    (A := fun ω : orbitRel.Quotient G T.X => Ind (stabilizer G ω.out) (K ω).T.Dart)
  finite_orbits_congr (T.forestDart K) (T.forestDart_bijective K).surjective fun _ _ => rfl

/- The weighted number of orbits of oriented edges of the forest. -/
private theorem weight_forest [Fintype (orbitRel.Quotient G T.X)] : weight G (T.forest K).Dart =
    ∑ ω : orbitRel.Quotient G T.X, weight (stabilizer G ω.out) (K ω).T.Dart := by
  have (ω : orbitRel.Quotient G T.X) :
      Finite (orbitRel.Quotient G (Ind (stabilizer G ω.out) (K ω).T.Dart)) := Ind.finite_orbits
  rw [← weight_congr (G := G) (Equiv.ofBijective _ (T.forestDart_bijective K)) (fun _ _ => rfl),
    weight_sigma]
  exact Finset.sum_congr rfl fun ω _ => Ind.weight_eq

/- Edges of the forest have finite stabilizers. -/
private theorem stabilizer_forestDart (d : (T.forest K).Dart) : Finite (stabilizer G d) := by
  obtain ⟨⟨ω, q, e⟩, rfl⟩ := (T.forestDart_bijective K).surjective d
  have h : stabilizer G (T.forestDart K ⟨ω, ⟨q, e⟩⟩) =
      stabilizer G (⟨q, e⟩ : Ind (stabilizer G ω.out) (K ω).T.Dart) := by
    rw [← stabilizer_sigma (A := fun ω : orbitRel.Quotient G T.X =>
      Ind (stabilizer G ω.out) (K ω).T.Dart) ω]
    ext g
    exact (T.forestDart_bijective K).injective.eq_iff
      (a := g • (⟨ω, ⟨q, e⟩⟩ : Σ ω : orbitRel.Quotient G T.X,
        Ind (stabilizer G ω.out) (K ω).T.Dart))
  rw [h]
  exact Finite.of_equiv _ (Ind.stabEquiv q e).symm.toEquiv

/- Every vertex of a cocompact tree can be replaced by a cocompact tree for its stabilizer. -/
theorem exists_blowup : ∃ (T' : FiniteTree G) (p : T'.X → T.X),
    (∀ (g : G) (z : T'.X), p (g • z) = g • p z) ∧ Function.Surjective p ∧
    (∀ z z', T'.T.Adj z z' → p z = p z' ∨ T.T.Adj (p z) (p z')) ∧
    (∀ d : T.T.Dart, ∃! e : T'.T.Dart, p e.fst = d.fst ∧ p e.snd = d.snd) ∧
    (∀ z : T'.X, ∃ (ω : orbitRel.Quotient G T.X) (x : (K ω).X),
      Nonempty (stabilizer G z ≃* stabilizer (stabilizer G ω.out) x)) ∧
    T'.kappa = T.kappa + weight G T.X + ∑ᶠ ω, (K ω).kappa := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G T.X)
  obtain ⟨a, ha, hp⟩ := T.exists_attach K
  have hs : Function.Surjective (proj (T := T) (K := K)) := fun y => by
    obtain ⟨q, hq⟩ := T.exists_proj y
    obtain ⟨x⟩ := (K (Quotient.mk'' y)).tree.connected.nonempty
    exact ⟨⟨_, ⟨q, x⟩⟩, hq⟩
  have hf (z z' : T.Total K) (h : (T.forest K).Adj z z') : proj z = proj z' := by
    obtain ⟨ω, q, x, x', _, rfl, rfl⟩ := h
    rfl
  let F : TreeOfTrees T.T (T.forest K) proj a :=
    ⟨T.tree, hf, hp, T.forest_acyclic K, T.forest_reachable K, hs⟩
  have hsymm (d : T.T.Dart) : proj (a d.symm) = d.snd := hp d.symm
  let gact : GraphAction G F.total := ⟨by
    rintro g z z' (h | ⟨d, rfl, rfl⟩)
    · exact Or.inl (GraphAction.smul_adj g h)
    · exact Or.inr ⟨g • d, ha g d, ha g d.symm⟩⟩
  have hm (g : G) (d) : F.dartMap (g • d) = g • F.dartMap d := by
    rcases d with d | d
    · rfl
    · exact Dart.ext _ _ (Prod.ext (ha g d) (ha g d.symm))
  have hfin (d : F.total.Dart) : Finite (stabilizer G d) := by
    obtain ⟨e, rfl⟩ := F.dartMap_bijective.surjective d
    have h : stabilizer G (F.dartMap e) = stabilizer G e := by
      ext g
      rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hm, F.dartMap_bijective.injective.eq_iff]
    rw [h]
    rcases e with e | e
    · have h' : stabilizer G (Sum.inl e : (T.forest K).Dart ⊕ T.T.Dart) = stabilizer G e := by
        ext g; exact Sum.inl_injective.eq_iff (a := g • e) (b := e)
      rw [h']
      exact T.stabilizer_forestDart K e
    · have h' : stabilizer G (Sum.inr e : (T.forest K).Dart ⊕ T.T.Dart) = stabilizer G e := by
        ext g; exact Sum.inr_injective.eq_iff (a := g • e) (b := e)
      rw [h']
      infer_instance
  have hinv (z z' : T.Total K) (h : F.total.Adj z z') (g : G) (hg : g • z = z') : g • z' ≠ z := by
    intro hg'
    rcases h with ⟨ω, q, x, x', h, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
    · have h₁ := eq_of_heq (Sigma.mk.inj hg).2
      have h₂ := eq_of_heq (Sigma.mk.inj hg').2
      exact (K ω).noinv x x' h (Ind.coc g q) (congrArg Ind.pt h₁) (congrArg Ind.pt h₂)
    · have h₁ := congrArg proj hg
      have h₂ := congrArg proj hg'
      rw [proj_smul, hp, hsymm] at h₁
      rw [proj_smul, hsymm, hp] at h₂
      exact T.noinv _ _ d.adj g h₁ h₂
  have := T.finite_total K
  have := T.finite_forest K
  have : Finite (orbitRel.Quotient G ((T.forest K).Dart ⊕ T.T.Dart)) := finite_orbits_sum
  let T' : FiniteTree G :=
    { X := T.Total K
      T := F.total
      tree := F.total_isTree
      noinv := hinv
      finite_edge := hfin
      finite_vertices := T.finite_total K
      finite_darts := finite_orbits_congr F.dartMap F.dartMap_bijective.surjective hm }
  refine ⟨T', proj, proj_smul, hs, ?_, ?_, ?_, ?_⟩
  · rintro z z' (h | ⟨d, rfl, rfl⟩)
    · exact Or.inl (hf _ _ h)
    · right
      rw [hp, hsymm]
      exact d.adj
  · intro d
    refine ⟨⟨(a d, a d.symm), Or.inr ⟨d, rfl, rfl⟩⟩, ⟨hp d, hsymm d⟩, ?_⟩
    rintro e ⟨h₁, h₂⟩
    obtain ⟨e | e, rfl⟩ := F.dartMap_bijective.surjective e
    · exact (d.adj.ne (h₁.symm.trans ((hf _ _ e.adj).trans h₂))).elim
    · have h₁' : e.fst = d.fst := (hp e).symm.trans h₁
      have h₂' : e.snd = d.snd := (hsymm e).symm.trans h₂
      obtain rfl : e = d := Dart.ext _ _ (Prod.ext h₁' h₂')
      rfl
  · rintro ⟨ω, q, x⟩
    refine ⟨ω, x, ⟨?_⟩⟩
    exact (MulEquiv.subgroupCongr (stabilizer_sigma (A := fun ω : orbitRel.Quotient G T.X =>
      Ind (stabilizer G ω.out) (K ω).X) ω ⟨q, x⟩)).trans (Ind.stabEquiv q x)
  · have h₁ : weight G T'.T.Dart = weight G (T.forest K).Dart + weight G T.T.Dart := by
      rw [← weight_sum]
      exact (weight_congr (G := G) (Equiv.ofBijective _ F.dartMap_bijective) hm).symm
    have h₂ : weight G T'.X = weight G (T.Total K) := rfl
    rw [kappa, h₁, h₂, T.weight_total K, T.weight_forest K, kappa, finsum_eq_sum_of_fintype]
    simp only [kappa]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    ring

end FiniteTree

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
