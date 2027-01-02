/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Bundled
public import Mathlib.SetTheory.ZFC.Ordinal
public import MathlibExt.ModelTheory.SetTheory.Zermelo

import Mathlib.ModelTheory.Satisfiability

/-!
# Bi-interpretation in Zermelo set theory

Zermelo set theory has well-founded bi-interpretable, nonisomorphic models and logically
distinct bi-interpretable extensions. A singleton chain is a member of a transitive set whose
members have at most one member each. In any model of ZF, the members of the transitive sets that
omit some singleton chain form a definable inner model of Z containing all internal ordinals and
failing replacement. The proof was promoted from an earlier FormalizedPapers
formalization of Freire and Hamkins, *Bi-interpretation in weak set theories*, Theorem 23.
-/

open FirstOrder CategoryTheory

namespace FirstOrder.Language.SetMembership

universe u v

@[expose] public section

/-- A type with a Mathlib structure in the pure membership language. -/
abbrev MembershipStructure.{w} : Type (w + 1) :=
  Bundled (fun M : Type w => setMembershipLanguage.Structure M)

/-- The binary membership relation of a bundled structure. -/
abbrev MembershipStructure.mem (M : MembershipStructure) : M → M → Prop :=
  @memRel M M.str

/-- The induced membership structure on a subclass. -/
abbrev MembershipStructure.restrict (M : MembershipStructure.{u}) (D : Set M) :
    MembershipStructure.{u} :=
  ⟨D, membershipStructure (fun x y => M.mem x.val y.val)⟩

/-- Restriction to a subclass agrees with the structure induced by the corresponding Mathlib
substructure. Closure under function symbols is vacuous in the pure membership language. -/
theorem MembershipStructure.restrict_str_eq_inducedStructure (M : MembershipStructure.{u})
    (D : Set M) :
    (M.restrict D).str = Substructure.inducedStructure
      (S := { carrier := D, fun_mem := fun f => Empty.elim f }) := by
  refine Structure.ext ?_ ?_
  · funext n f
    exact Empty.elim f
  · funext n r xs
    rcases r with ⟨hr⟩
    subst hr
    apply propext
    change M.mem (xs 0).val (xs 1).val ↔
      @Structure.RelMap _ M M.str _ membershipSymbol (Subtype.val ∘ xs)
    rw [relMap_membershipSymbol]
    rfl

/-- Closure of a subclass under taking members of its elements in the ambient structure. -/
def MembershipStructure.IsTransitiveClass (M : MembershipStructure.{u}) (D : Set M) : Prop :=
  ∀ x y, M.mem x y → y ∈ D → x ∈ D

/-- The internal criterion for an ordinal is a transitive set of transitive sets.
Membership induction gives the usual ordinal criterion in models of Zermelo set theory. -/
def MembershipStructure.IsInternalOrdinal (M : MembershipStructure.{u}) (x : M) : Prop :=
  M.IsTransitiveClass {y | M.mem y x} ∧
    ∀ y, M.mem y x → M.IsTransitiveClass {z | M.mem z y}

/-- Tuple representatives and a decoding map. IsInterpretation imposes definability and surjectivity;
equality of decoded values supplies the quotient relation of Definition 2. -/
structure ModelCoding (M : MembershipStructure.{u}) (N : MembershipStructure.{v}) where
  /-- The finite length of a tuple of representatives. -/
  arity : ℕ
  /-- The admissible tuples; interpretation requires this domain to be definable. -/
  domain : (Fin arity → M.α) → Prop
  /-- Decode a representative; interpretation requires surjectivity and definable kernel. -/
  decode : {x // domain x} → N.α

/-- The kernel of decoding, restricted to two valid tuples of representatives. -/
def ModelCoding.Equality {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (I : ModelCoding M N) (x : Fin 2 × Fin I.arity → M.α) : Prop :=
  ∃ (hx : I.domain (fun i => x (0, i))) (hy : I.domain (fun i => x (1, i))),
    I.decode ⟨fun i => x (0, i), hx⟩ = I.decode ⟨fun i => x (1, i), hy⟩

/-- Membership pulled back along decoding, restricted to valid tuples. -/
def ModelCoding.Membership {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (I : ModelCoding M N) (x : Fin 2 × Fin I.arity → M.α) : Prop :=
  ∃ (hx : I.domain (fun i => x (0, i))) (hy : I.domain (fun i => x (1, i))),
    N.mem (I.decode ⟨fun i => x (0, i), hx⟩) (I.decode ⟨fun i => x (1, i), hy⟩)

/-- Interpretation by a definable tuple domain and definable quotient relations (Definition 2).
Each defining formula may use finitely many parameters from the ambient structure. -/
def ModelCoding.IsInterpretation {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (I : ModelCoding M N) : Prop :=
  Function.Surjective I.decode ∧ Set.univ.Definable setMembershipLanguage {x | I.domain x} ∧
    Set.univ.Definable setMembershipLanguage {x | I.Equality x} ∧
    Set.univ.Definable setMembershipLanguage {x | I.Membership x}

/-- The graph on representatives of decoding through I and then J. It is a relation, as required for quotient
interpretations in §2. -/
def ModelCoding.RoundTrip {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (I : ModelCoding M N) (J : ModelCoding N M)
    (x : Unit ⊕ (Fin J.arity × Fin I.arity) → M.α) : Prop :=
  ∃ h : ∀ j, I.domain (fun i => x (.inr (j, i))),
    ∃ h' : J.domain (fun j => I.decode ⟨fun i => x (.inr (j, i)), h j⟩),
      J.decode ⟨fun j => I.decode ⟨fun i => x (.inr (j, i)), h j⟩, h'⟩ = x (.inl ())

/-- Two interpretations whose composite graphs are definable in both original models (Definition 4). -/
def MembershipStructure.BiInterpretable (M : MembershipStructure.{u}) (N : MembershipStructure.{v}) : Prop :=
  ∃ (I : ModelCoding M N) (J : ModelCoding N M),
    I.IsInterpretation ∧ J.IsInterpretation ∧
      Set.univ.Definable setMembershipLanguage {x | I.RoundTrip J x} ∧
      Set.univ.Definable setMembershipLanguage {x | J.RoundTrip I x}

/-- A parameter-free syntactic interpretation scheme, fixed before quantifying over models. -/
structure InterpretationScheme where
  /-- The fixed finite tuple length for the interpretation. -/
  arity : ℕ
  /-- The formula defining the admissible tuples. -/
  domain : MembershipFormula (Fin arity)
  /-- The formula defining equality in the interpreted quotient. -/
  equality : MembershipFormula (Fin 2 × Fin arity)
  /-- The formula defining membership in the interpreted quotient. -/
  membership : MembershipFormula (Fin 2 × Fin arity)

/-- The formulas of a scheme define precisely the domain, equality and membership of a coding. -/
def InterpretationScheme.Realizes {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (S : InterpretationScheme) (I : ModelCoding M N) : Prop :=
  ∃ h : S.arity = I.arity,
    (∀ x, I.domain x ↔ Formula.Realize (M := M) S.domain (x ∘ Fin.cast h)) ∧
    (∀ x, I.Equality x ↔ Formula.Realize (M := M) S.equality
      (fun i => x (i.1, Fin.cast h i.2))) ∧
    (∀ x, I.Membership x ↔ Formula.Realize (M := M) S.membership
      (fun i => x (i.1, Fin.cast h i.2)))

/-- A fixed first-order formula defines the composite decoding relation. -/
def UniformRoundTrip {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (S T : InterpretationScheme)
    (φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity)))
    (I : ModelCoding M N) (J : ModelCoding N M) : Prop :=
  ∃ (hi : S.arity = I.arity) (hj : T.arity = J.arity),
    ∀ x, I.RoundTrip J x ↔ Formula.Realize (M := M) φ (fun i => match i with
      | .inl z => x (.inl z)
      | .inr (j, k) => x (.inr (Fin.cast hj j, Fin.cast hi k)))

/-- The same two schemes and composite formulas work in every model of both theories.
This is the uniform semantic presentation of Definition 6. -/
def UniformBiInterpretation (T₁ T₂ : MembershipTheory)
    (S T : InterpretationScheme)
    (φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity)))
    (ψ : MembershipFormula (Unit ⊕ (Fin S.arity × Fin T.arity))) : Prop :=
  (∀ M : MembershipStructure.{u}, (Nonempty M ∧ M ⊨ T₁) →
    ∃ (N : MembershipStructure.{u}) (I : ModelCoding M N) (J : ModelCoding N M),
      (Nonempty N ∧ N ⊨ T₂) ∧
        Function.Surjective I.decode ∧ Function.Surjective J.decode ∧
        S.Realizes I ∧ T.Realizes J ∧ UniformRoundTrip S T φ I J ∧
          UniformRoundTrip T S ψ J I) ∧
  (∀ N : MembershipStructure.{u}, (Nonempty N ∧ N ⊨ T₂) →
    ∃ (M : MembershipStructure.{u}) (I : ModelCoding M N) (J : ModelCoding N M),
      (Nonempty M ∧ M ⊨ T₁) ∧
        Function.Surjective I.decode ∧ Function.Surjective J.decode ∧
        S.Realizes I ∧ T.Realizes J ∧ UniformRoundTrip S T φ I J ∧
          UniformRoundTrip T S ψ J I)

/-- Theory-level bi-interpretability by fixed schemes and fixed definable inverse relations (§3). -/
def BiInterpretableTheories (T₁ T₂ : MembershipTheory) : Prop :=
  ∃ (S T : InterpretationScheme)
    (φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity)))
    (ψ : MembershipFormula (Unit ⊕ (Fin S.arity × Fin T.arity))),
    UniformBiInterpretation.{u} T₁ T₂ S T φ ψ

/-- The theories have different classes of nonempty models, not just different axiom lists. -/
def LogicallyDistinct (T₁ T₂ : MembershipTheory) : Prop :=
  ¬ ∀ M : MembershipStructure.{u},
    (Nonempty M ∧ M ⊨ T₁) ↔ (Nonempty M ∧ M ⊨ T₂)

/-- Any bi-interpretable nonempty models of the theory are isomorphic (§6). -/
def SemanticallyTight (T : MembershipTheory) : Prop :=
  ∀ M N : MembershipStructure.{u},
    (Nonempty M ∧ M ⊨ T) → (Nonempty N ∧ N ⊨ T) →
    M.BiInterpretable N → Nonempty (M ≃[setMembershipLanguage] N)

/-- The two-model consequence of solidity: mutual interpretations with one definable
composite force the two models to be isomorphic. -/
def SemanticallySolid (T : MembershipTheory) : Prop :=
  ∀ (M N : MembershipStructure.{u}) (I : ModelCoding M N) (J : ModelCoding N M),
    (Nonempty M ∧ M ⊨ T) → (Nonempty N ∧ N ⊨ T) →
    I.IsInterpretation → J.IsInterpretation →
    Set.univ.Definable setMembershipLanguage {x | I.RoundTrip J x} →
      Nonempty (M ≃[setMembershipLanguage] N)

/-- Bi-interpretable extensions have the same semantic consequences (§6). -/
def Tight (T : MembershipTheory) : Prop :=
  ∀ T₁ T₂ : MembershipTheory, T ⊆ T₁ → T ⊆ T₂ →
    BiInterpretableTheories.{u} T₁ T₂ → ¬LogicallyDistinct.{u} T₁ T₂

/-- The unary coding of a subclass by inclusion. Definability of the subclass makes this an
interpretation; decoding sends its sole coordinate to the same element of the restriction. -/
abbrev inclusionCoding (M : MembershipStructure.{u}) (D : Set M.α) :
    ModelCoding M (M.restrict D) where
  arity := 1
  domain v := v 0 ∈ D
  decode v := ⟨v.val 0, v.property⟩

/-- Mathlib's universe of sets as a bundled first-order membership structure. -/
abbrev zfSetMembershipStructure.{w} : MembershipStructure.{w + 1} :=
  ⟨ZFSet.{w}, membershipStructure (· ∈ ·)⟩

/-- The bundled first-order structure uses the membership relation of Mathlib's ZF sets. -/
theorem zfSetMembershipStructure_mem (x y : ZFSet.{u}) :
    zfSetMembershipStructure.mem x y ↔ x ∈ y :=
  Iff.rfl

/-- On Mathlib's ZF sets, the members of a set form a transitive class exactly when the set is
transitive. -/
theorem isTransitiveClass_zfSet_iff (x : ZFSet.{u}) :
    zfSetMembershipStructure.IsTransitiveClass {y | y ∈ x} ↔ x.IsTransitive := by
  rw [ZFSet.isTransitive_iff_mem_trans]
  exact ⟨fun h _ _ hab hb => h _ _ hab hb, fun h _ _ hab hb => h hab hb⟩

/-- The internal ordinal criterion agrees with Mathlib's ordinal predicate on ZF sets. -/
theorem isInternalOrdinal_zfSet_iff (x : ZFSet.{u}) :
    zfSetMembershipStructure.IsInternalOrdinal x ↔ x.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact and_congr (isTransitiveClass_zfSet_iff x) (forall_congr' fun y =>
    imp_congr_right fun _ => isTransitiveClass_zfSet_iff y)

/-- Realization by a parameter-free scheme and surjective decoding give an interpretation. -/
theorem InterpretationScheme.Realizes.isInterpretation {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    {S : InterpretationScheme} {I : ModelCoding M N}
    (hS : S.Realizes I) (hI : Function.Surjective I.decode) : I.IsInterpretation := by
  obtain ⟨h, hd, he, hm⟩ := hS
  have hp {α : Type} (φ : MembershipFormula α) (p : (α → M.α) → Prop)
      (hp : ∀ x, p x ↔ φ.Realize x) :
      Set.univ.Definable setMembershipLanguage {x | p x} := by
    apply Set.Definable.mono (B := Set.univ) _ (Set.empty_subset _)
    apply Set.empty_definable_iff.mpr
    exact ⟨φ, Set.ext (fun x => hp x)⟩
  refine ⟨hI, ?_, ?_, ?_⟩
  · apply hp (S.domain.relabel (Fin.cast h)) I.domain
    intro x
    exact (hd x).trans Formula.realize_relabel.symm
  · apply hp (S.equality.relabel (fun i => (i.1, Fin.cast h i.2))) I.Equality
    intro x
    exact (he x).trans Formula.realize_relabel.symm
  · apply hp (S.membership.relabel (fun i => (i.1, Fin.cast h i.2))) I.Membership
    intro x
    exact (hm x).trans Formula.realize_relabel.symm

/-- A fixed formula for a composite decoding relation gives its definability with parameters. -/
theorem UniformRoundTrip.definable {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    {S T : InterpretationScheme}
    {φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity))}
    {I : ModelCoding M N} {J : ModelCoding N M} (h : UniformRoundTrip S T φ I J) :
    Set.univ.Definable setMembershipLanguage {x | I.RoundTrip J x} := by
  obtain ⟨hi, hj, hφ⟩ := h
  let f : Unit ⊕ (Fin T.arity × Fin S.arity) → Unit ⊕ (Fin J.arity × Fin I.arity) :=
    Sum.map id (fun p => (Fin.cast hj p.1, Fin.cast hi p.2))
  apply Set.Definable.mono (B := Set.univ) _ (Set.empty_subset _)
  apply Set.empty_definable_iff.mpr
  refine ⟨φ.relabel f, Set.ext (fun v => ?_)⟩
  change I.RoundTrip J v ↔ Formula.Realize (φ.relabel f) v
  rw [Formula.realize_relabel]
  have he : v ∘ f = (fun i => match i with
      | .inl z => v (.inl z)
      | .inr (j, k) => v (.inr (Fin.cast hj j, Fin.cast hi k))) := by
    funext i
    cases i with
    | inl z => rfl
    | inr z => cases z; rfl
  rw [he]
  exact hφ v

/-- Two realized schemes and two realized composite formulas give a bi-interpretation. -/
theorem biInterpretable_of_uniformWitness {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (S T : InterpretationScheme)
    (φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity)))
    (ψ : MembershipFormula (Unit ⊕ (Fin S.arity × Fin T.arity)))
    (I : ModelCoding M N) (J : ModelCoding N M)
    (hI : Function.Surjective I.decode) (hJ : Function.Surjective J.decode)
    (hS : S.Realizes I) (hT : T.Realizes J)
    (hφ : UniformRoundTrip S T φ I J) (hψ : UniformRoundTrip T S ψ J I) : M.BiInterpretable N := by
  exact ⟨I, J, hS.isInterpretation hI, hT.isInterpretation hJ, hφ.definable, hψ.definable⟩

/-- Model bi-interpretability is symmetric. -/
theorem MembershipStructure.BiInterpretable.symm {M : MembershipStructure.{u}}
    {N : MembershipStructure.{v}} (h : M.BiInterpretable N) : N.BiInterpretable M := by
  obtain ⟨I, J, hI, hJ, hIJ, hJI⟩ := h
  exact ⟨J, I, hJ, hI, hJI, hIJ⟩

/-- The two-model consequence of solidity implies semantic tightness. -/
theorem SemanticallySolid.semanticallyTight {T : MembershipTheory} (h : SemanticallySolid.{u} T) :
    SemanticallyTight.{u} T := by
  intro M N hM hN hMN
  obtain ⟨I, J, hI, hJ, hIJ, _⟩ := hMN
  exact h M N I J hM hN hI hJ hIJ

end

/-- The truth of `φ` in `M` at the assignment `v`. -/
private abbrev MembershipStructure.Realize (M : MembershipStructure.{u}) {α : Type}
    (φ : MembershipFormula α) (v : α → M) : Prop :=
  @Formula.Realize setMembershipLanguage M M.str α φ v

/-- `M` is a nonempty model of `T`. -/
private abbrev MembershipStructure.Models (M : MembershipStructure.{u}) (T : MembershipTheory) :
    Prop :=
  Nonempty M ∧ @Theory.Model _ M M.str T

private theorem universe_zf : zfSetMembershipStructure.{u}.Models zfTheory := by
  classical
  let := zfSetMembershipStructure.{u}.str
  refine ⟨inferInstance, (model_zfTheory_iff _).mpr ⟨(model_zermeloTheory_iff _).mpr
    ⟨?_, ?_, ?_, ?_, ?_, ?_, fun n φ => ?_, fun n φ => ?_⟩,
      (model_replacementTheory_iff _).mpr fun n φ => ?_⟩⟩
  · exact (realize_extensionalitySentence _).mpr fun _ _ h => ZFSet.ext h
  · exact (realize_emptySentence _).mpr ⟨∅, ZFSet.notMem_empty⟩
  · exact (realize_pairingSentence _).mpr fun x y => ⟨{x, y}, fun _ => ZFSet.mem_pair⟩
  · exact (realize_unionSentence _).mpr fun x => ⟨ZFSet.sUnion x, fun _ => ZFSet.mem_sUnion⟩
  · exact (realize_powersetSentence _).mpr fun x => ⟨ZFSet.powerset x, fun _ => ZFSet.mem_powerset⟩
  · exact (realize_infinitySentence _).mpr ⟨ZFSet.omega, ⟨∅, ZFSet.notMem_empty, ZFSet.omega_zero⟩,
      fun x hx => ⟨insert x x, fun _ => ZFSet.mem_insert_iff.trans or_comm, ZFSet.omega_succ hx⟩⟩
  · exact (realize_separationSentence _ n φ).mpr fun a x =>
      ⟨_, fun _ => ZFSet.mem_sep (p := fun z => φ.Realize (Sum.elim a fun _ => z)) (x := x)⟩
  · exact (realize_inductionSentence _ n φ).mpr fun a h x => ZFSet.inductionOn x h
  · refine (realize_replacementSentence _ n φ).mpr fun a x h => ?_
    choose! f hf hu using h
    let := Classical.allZFSetDefinable (fun v : Fin 1 → ZFSet.{u} => f (v 0))
    exact ⟨ZFSet.image f x, fun z => ZFSet.mem_image.trans (exists_congr fun y =>
      and_congr_right fun hy => ⟨fun h : f y = z => h ▸ hf y hy, fun h => (hu y hy z h).symm⟩)⟩

section InnerModel

/-! ### Definability -/

variable {M : MembershipStructure.{u}} {A : Set M} {α β : Type}

/-- `p` is definable in `M` by a formula with parameters from `A`. -/
private abbrev MembershipStructure.Definable (M : MembershipStructure.{u}) (A : Set M) {α : Type}
    (p : (α → M) → Prop) : Prop :=
  @Set.Definable M A setMembershipLanguage M.str α {v | p v}

/-- `f` is definable from `A`: a formula with parameters from `A` defines its graph in `M`. -/
private abbrev MembershipStructure.DefinableTerm (M : MembershipStructure.{u}) (A : Set M)
    {α : Type} (f : (α → M) → M) : Prop :=
  @Set.DefinableFun M setMembershipLanguage M.str α A f

/-- `F` maps the functions definable from `A` to functions definable from `A`. -/
private abbrev MembershipStructure.DefinableStep (M : MembershipStructure.{u}) (A : Set M)
    (F : M → M) : Prop :=
  ∀ ⦃α : Type⦄ ⦃f : (α → M) → M⦄, M.DefinableTerm A f → M.DefinableTerm A fun v => F (f v)

variable {p q : (α → M) → Prop} {f g : (α → M) → M}

private theorem def_congr (hp : M.Definable A p) (he : ∀ v, p v ↔ q v) : M.Definable A q := by
  rwa [show q = p from funext fun v => propext (he v).symm]

private theorem def_and (hp : M.Definable A p) (hq : M.Definable A q) :
    M.Definable A fun v => p v ∧ q v := by
  let := M.str
  exact Set.Definable.inter hp hq

private theorem def_or (hp : M.Definable A p) (hq : M.Definable A q) :
    M.Definable A fun v => p v ∨ q v := by
  let := M.str
  exact Set.Definable.union hp hq

private theorem def_not (hp : M.Definable A p) : M.Definable A fun v => ¬p v := by
  let := M.str
  exact Set.Definable.compl hp

private theorem def_imp (hp : M.Definable A p) (hq : M.Definable A q) :
    M.Definable A fun v => p v → q v :=
  def_congr (def_or (def_not hp) hq) fun _ => imp_iff_not_or.symm

private theorem def_iff (hp : M.Definable A p) (hq : M.Definable A q) :
    M.Definable A fun v => p v ↔ q v :=
  def_congr (def_and (def_imp hp hq) (def_imp hq hp)) fun _ => iff_def.symm

private theorem def_reindex (hp : M.Definable A p) (r : α → β) :
    M.Definable A fun v => p (v ∘ r) := by
  let := M.str
  exact Set.Definable.preimage_comp r hp

private theorem def_exists {p : M → (α → M) → Prop}
    (hp : M.Definable A fun v : α ⊕ Unit → M => p (v (.inr ())) (v ∘ Sum.inl)) :
    M.Definable A fun v => ∃ x, p x v := by
  let := M.str
  exact def_congr (Set.Definable.exists_of_finite hp)
    fun _ => ⟨fun ⟨a, ha⟩ => ⟨a (), ha⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

private theorem def_forall {p : M → (α → M) → Prop}
    (hp : M.Definable A fun v : α ⊕ Unit → M => p (v (.inr ())) (v ∘ Sum.inl)) :
    M.Definable A fun v => ∀ x, p x v :=
  def_congr (def_not (def_exists (p := fun x v => ¬p x v) (def_not hp))) fun _ => not_exists_not

private theorem term_var (i : α) : M.DefinableTerm A fun v => v i := by
  let := M.str
  exact Set.DefinableFun.proj setMembershipLanguage

private theorem term_param (x : M) : M.DefinableTerm Set.univ fun _ : α → M => x := by
  let := M.str
  exact setMembershipLanguage.definableFun_const α (Set.mem_univ x)

private theorem term_reindex (hf : M.DefinableTerm A f) (r : α → β) :
    M.DefinableTerm A fun v => f (v ∘ r) :=
  def_reindex (p := fun v : Option α → M => f (v ∘ some) = v none) hf (Option.map r)

private theorem term_eq (hf : M.DefinableTerm A f) (hg : M.DefinableTerm A g) :
    M.Definable A fun v => f v = g v := by
  let := M.str
  exact Set.DefinableFun.ofPred_eq hf hg

private theorem term_mem (hf : M.DefinableTerm A f) (hg : M.DefinableTerm A g) :
    M.Definable A fun v => M.mem (f v) (g v) := by
  let := M.str
  refine Set.Definable.preimage_map (F := fun v => ![f v, g v]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)
    (S := {v | M.mem (v 0) (v 1)}) (Set.Definable.mono (Set.empty_definable_iff.mpr
      ⟨membershipSymbol.formula₂ (.var 0) (.var 1), Set.ext fun v => ?_⟩) (Set.empty_subset A))
  exact (Formula.realize_rel₂ (R := membershipSymbol) (t₁ := .var 0) (t₂ := .var 1) (v := v)).symm

/-- If a relation on `x` and `y` that is definable from `A` is equivalent to `F x = y`, then `F`
maps the functions definable from `A` to functions definable from `A`. -/
private theorem term_of_graph {F : M → M} {P : M → M → Prop}
    (hP : M.Definable A fun v : Fin 2 → M => P (v 0) (v 1)) (he : ∀ x y, F x = y ↔ P x y) :
    M.DefinableStep A F := fun _ _ hf => by
  let := M.str
  exact Set.DefinableFun.comp (f := fun v : Unit → M => F (v ()))
    (fun _ => hf) (def_congr (def_reindex hP ![some (), none]) fun _ => (he _ _).symm)

private theorem definable_iff_formula :
    M.Definable Set.univ p ↔ ∃ (n : ℕ) (a : Fin n → M) (φ : MembershipFormula (Fin n ⊕ α)),
      ∀ v, p v ↔ M.Realize φ (Sum.elim a v) := by
  let := M.str
  constructor
  · intro hp
    obtain ⟨s, _, hs⟩ := Set.definable_iff_finitely_definable.mp hp
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hs
    refine ⟨_, fun i => (s.equivFin.symm i).val, φ.relabel (Sum.map s.equivFin id), fun v => ?_⟩
    refine (Set.ext_iff.mp hφ v).trans (.trans (iff_of_eq (congrArg φ.Realize ?_))
      Formula.realize_relabel.symm)
    ext (i | i) <;> simp
  · rintro ⟨n, a, φ, hφ⟩
    refine Set.definable_iff_exists_formula_sum.mpr
      ⟨φ.relabel (Sum.map (fun i => ⟨a i, Set.mem_univ _⟩) id), Set.ext fun v => ?_⟩
    refine (hφ v).trans (.trans (iff_of_eq (congrArg _ ?_)) Formula.realize_relabel.symm)
    ext (i | i) <;> rfl

/-! ### Zermelo set theory inside a model -/

private theorem MembershipStructure.Models.zermelo (hM : M.Models zfTheory) :
    M.Models zermeloTheory :=
  ⟨hM.1, ((@model_zfTheory_iff M M.str).mp hM.2).1⟩

variable (hZ : M.Models zermeloTheory)

include hZ

private theorem zermelo_extensionality {x y : M} (h : ∀ z, M.mem z x ↔ M.mem z y) : x = y :=
  (realize_extensionalitySentence M).mp
    (hZ.2.realize_of_mem _ extensionalitySentence_mem_zermeloTheory) x y h

private theorem zermelo_separate {p : M → Prop}
    (hp : M.Definable Set.univ fun v : Unit → M => p (v ())) (x : M) :
    ∃ y, ∀ z, M.mem z y ↔ M.mem z x ∧ p z := by
  obtain ⟨n, a, φ, hφ⟩ := definable_iff_formula.mp hp
  obtain ⟨y, hy⟩ := (realize_separationSentence M n φ).mp
    (hZ.2.realize_of_mem _ (separationSentence_mem_zermeloTheory n φ)) a x
  exact ⟨y, fun z => (hy z).trans (and_congr_right fun _ => (hφ fun _ => z).symm)⟩

private theorem zermelo_induction {p : M → Prop}
    (hp : M.Definable Set.univ fun v : Unit → M => p (v ()))
    (h : ∀ x, (∀ y, M.mem y x → p y) → p x) : ∀ x, p x := by
  obtain ⟨n, a, φ, hφ⟩ := definable_iff_formula.mp hp
  have hφ' x : p x ↔ M.Realize φ (Sum.elim a fun _ => x) := hφ fun _ => x
  simp only [hφ'] at h ⊢
  exact (realize_inductionSentence M n φ).mp
    (hZ.2.realize_of_mem _ (inductionSentence_mem_zermeloTheory n φ)) a h

omit hZ in
private theorem zf_replace (hM : M.Models zfTheory) {p : M → M → Prop}
    (hp : M.Definable Set.univ fun v : Fin 2 → M => p (v 0) (v 1))
    (hu : ∀ y z w, p y z → p y w → w = z) (x : M) :
    ∃ b, ∀ z, M.mem z b ↔ ∃ y, M.mem y x ∧ p y z := by
  obtain ⟨s, hs⟩ := zermelo_separate hM.zermelo (p := fun y => ∃ z, p y z)
    (def_exists (def_reindex hp ![Sum.inl (), Sum.inr ()])) x
  obtain ⟨n, a, φ, hφ⟩ := definable_iff_formula.mp hp
  have hφ' y z : p y z ↔ M.Realize φ (Sum.elim a ![y, z]) := hφ ![y, z]
  simp only [hφ'] at hs hu ⊢
  obtain ⟨b, hb⟩ := (realize_replacementSentence M n φ).mp (hM.2.realize_of_mem _
    (.inr (replacementSentence_mem_replacementTheory n φ))) a s
      fun y hy => ((hs y).mp hy).2.imp fun z hz => ⟨hz, fun w hw => hu y z w hz hw⟩
  exact ⟨b, fun z => (hb z).trans (exists_congr fun y =>
    ⟨fun h => ⟨((hs y).mp h.1).1, h.2⟩, fun h => ⟨(hs y).mpr ⟨h.1, z, h.2⟩, h.2⟩⟩)⟩

private theorem zermelo_exists_empty : ∃ x : M, ∀ y, ¬M.mem y x :=
  (realize_emptySentence M).mp (hZ.2.realize_of_mem _ emptySentence_mem_zermeloTheory)

private theorem zermelo_exists_pair (x y : M) : ∃ p, ∀ z, M.mem z p ↔ z = x ∨ z = y :=
  (realize_pairingSentence M).mp (hZ.2.realize_of_mem _ pairingSentence_mem_zermeloTheory) x y

private theorem zermelo_exists_union (x : M) : ∃ y, ∀ z, M.mem z y ↔ ∃ a, M.mem a x ∧ M.mem z a :=
  (realize_unionSentence M).mp (hZ.2.realize_of_mem _ unionSentence_mem_zermeloTheory) x

private theorem zermelo_exists_power (x : M) :
    ∃ y, ∀ z, M.mem z y ↔ ∀ a, M.mem a z → M.mem a x :=
  (realize_powersetSentence M).mp (hZ.2.realize_of_mem _ powersetSentence_mem_zermeloTheory) x

/-- The empty set of `M`, a nonempty model of Zermelo set theory. -/
private noncomputable def InternalEmpty : M :=
  (zermelo_exists_empty hZ).choose

/-- The unordered pair of `x` and `y` in `M`, a nonempty model of Zermelo set theory. -/
private noncomputable def InternalPair (x y : M) : M :=
  (zermelo_exists_pair hZ x y).choose

/-- The union of the members of `x` in `M`, a nonempty model of Zermelo set theory. -/
private noncomputable def InternalUnion (x : M) : M :=
  (zermelo_exists_union hZ x).choose

/-- The power set of `x` in `M`, a nonempty model of Zermelo set theory. -/
private noncomputable def InternalPower (x : M) : M :=
  (zermelo_exists_power hZ x).choose

private theorem mem_empty (x : M) : ¬M.mem x (InternalEmpty hZ) :=
  (zermelo_exists_empty hZ).choose_spec x

private theorem mem_pair {x y z : M} : M.mem z (InternalPair hZ x y) ↔ z = x ∨ z = y :=
  (zermelo_exists_pair hZ x y).choose_spec z

private theorem mem_singleton {x z : M} : M.mem z (InternalPair hZ x x) ↔ z = x :=
  (mem_pair hZ).trans (or_self_iff ..)

private theorem empty_ne_singleton (x : M) : InternalEmpty hZ ≠ InternalPair hZ x x := fun h =>
  mem_empty hZ x (h ▸ (mem_singleton hZ).mpr rfl)

private theorem mem_union {x z : M} :
    M.mem z (InternalUnion hZ x) ↔ ∃ y, M.mem y x ∧ M.mem z y :=
  (zermelo_exists_union hZ x).choose_spec z

private theorem mem_power {x z : M} :
    M.mem z (InternalPower hZ x) ↔ ∀ y, M.mem y z → M.mem y x :=
  (zermelo_exists_power hZ x).choose_spec z

/-- One step of `definability`. Later rules add the notions and operations defined below. -/
local syntax "definability_step" : tactic

/-- Reduces the definability of a relation or a function to that of its parts, where possible. -/
local macro "definability" : tactic => `(tactic| repeat' definability_step)

local macro_rules
  | `(tactic| definability_step) => `(tactic| first | exact term_var _ | with_reducible first
    | exact term_param _ | assumption | apply def_and | apply def_or | apply def_not
    | apply def_iff | apply def_imp | apply def_exists | apply def_forall | apply term_eq
    | apply term_mem)

/-- In a nonempty model of Zermelo set theory, `f` is definable from `A` if a relation on `x` and
`v` that is definable from `A` holds exactly when `x` is a member of `f v`. -/
private theorem term_of_mem {q : M → (α → M) → Prop}
    (hq : M.Definable A fun v : α ⊕ Unit → M => q (v (.inr ())) (v ∘ Sum.inl))
    (he : ∀ v x, M.mem x (f v) ↔ q x v) : M.DefinableTerm A f :=
  def_congr (def_forall (p := fun x (v : Option α → M) => M.mem x (v none) ↔ q x (v ∘ some))
    (def_iff (term_mem (term_var _) (term_var _)) (def_reindex hq (Sum.map some id))))
    fun _ => ⟨fun h => zermelo_extensionality hZ fun x => (he _ x).trans (h x).symm,
      fun h x => h ▸ he _ x⟩

private theorem term_empty : M.DefinableTerm A fun _ : α → M => InternalEmpty hZ :=
  term_of_mem hZ (q := fun y _ => y ≠ y) (by definability) fun _ _ =>
    iff_of_false (mem_empty hZ _) fun h => h rfl

private theorem term_pair (hf : M.DefinableTerm A f) (hg : M.DefinableTerm A g) :
    M.DefinableTerm A fun v => InternalPair hZ (f v) (g v) :=
  term_of_mem hZ (q := fun x v => x = f v ∨ x = g v) (def_or (term_eq (term_var _)
    (term_reindex hf _)) (term_eq (term_var _) (term_reindex hg _))) fun _ _ => mem_pair hZ

private theorem term_union (hf : M.DefinableTerm A f) :
    M.DefinableTerm A fun v => InternalUnion hZ (f v) :=
  term_of_mem hZ (q := fun x v => ∃ y, M.mem y (f v) ∧ M.mem x y) (def_exists (def_and
    (term_mem (term_var _) (term_reindex hf _)) (term_mem (term_var _) (term_var _))))
    fun _ _ => mem_union hZ

private theorem term_power (hf : M.DefinableTerm A f) :
    M.DefinableTerm A fun v => InternalPower hZ (f v) :=
  term_of_mem hZ (q := fun x v => ∀ y, M.mem y x → M.mem y (f v)) (def_forall (def_imp
    (term_mem (term_var _) (term_var _)) (term_mem (term_var _) (term_reindex hf _))))
    fun _ _ => mem_power hZ

local macro_rules
  | `(tactic| definability_step) => `(tactic| with_reducible first
    | exact term_empty _ | apply term_pair | apply term_union | apply term_power)

/-- `x` is a subset of `y` in the sense of `M`. -/
private def InternalSubset (M : MembershipStructure.{u}) (x y : M) : Prop :=
  ∀ z, M.mem z x → M.mem z y

/-- `x` is a transitive set in the sense of `M`. -/
private def InternalTransitive (M : MembershipStructure.{u}) (x : M) : Prop :=
  ∀ y, M.mem y x → InternalSubset M y x

/-- The union of `x` and `y` in `M`, a nonempty model of Zermelo set theory. -/
private noncomputable def InternalBinaryUnion (x y : M) : M :=
  InternalUnion hZ (InternalPair hZ x y)

private theorem mem_binaryUnion {x y z : M} :
    M.mem z (InternalBinaryUnion hZ x y) ↔ M.mem z x ∨ M.mem z y := by
  simp [InternalBinaryUnion, mem_union, mem_pair, or_and_right, exists_or]

/-- `t` is the least transitive set with the member `x` in the sense of `M`. -/
private def InternalClosure (M : MembershipStructure.{u}) (x t : M) : Prop :=
  InternalTransitive M t ∧ M.mem x t ∧
    ∀ s, InternalTransitive M s → M.mem x s → InternalSubset M t s

local macro_rules
  | `(tactic| definability_step) => `(tactic| delta InternalSubset InternalTransitive
      InternalBinaryUnion InternalClosure)

private theorem closure_unique {x s t : M} (hs : InternalClosure M x s)
    (ht : InternalClosure M x t) : t = s :=
  zermelo_extensionality hZ fun z => ⟨ht.2.2 s hs.1 hs.2.1 z, hs.2.2 t ht.1 ht.2.1 z⟩

omit hZ

variable (hM : M.Models zfTheory)

include hM

private theorem closure_exists : ∀ x, ∃ t, InternalClosure M x t := by
  refine zermelo_induction hM.zermelo (by definability) fun a ih => ?_
  obtain ⟨b, hb⟩ := zf_replace hM (p := InternalClosure M) (by definability)
    (fun _ _ _ => closure_unique hM.zermelo) a
  have ht z : M.mem z (InternalBinaryUnion hM.zermelo (InternalPair hM.zermelo a a)
      (InternalUnion hM.zermelo b)) ↔ z = a ∨ ∃ y, M.mem y a ∧ ∃ s, InternalClosure M y s ∧
        M.mem z s := by
    simp only [mem_binaryUnion, mem_singleton, mem_union, hb]
    grind
  refine ⟨_, fun z hz w hw => (ht w).mpr (.inr ?_), (ht a).mpr (.inl rfl), fun s hs has z hz => ?_⟩
  · obtain rfl | ⟨y, hy, s, hcl, hzs⟩ := (ht z).mp hz
    · exact ⟨w, hw, (ih w hw).imp fun s hcl => ⟨hcl, hcl.2.1⟩⟩
    · exact ⟨y, hy, s, hcl, hcl.1 z hzs w hw⟩
  · obtain rfl | ⟨y, hy, t, hcl, hzt⟩ := (ht z).mp hz
    · exact has
    · exact hcl.2.2 s hs (hs a has y hy) z hzt

/-- The least transitive set with the member `x` in `M`, a nonempty model of ZF. -/
private noncomputable def InternalTC (x : M) : M :=
  (closure_exists hM x).choose

private theorem tc_spec (x : M) : InternalClosure M x (InternalTC hM x) :=
  (closure_exists hM x).choose_spec

private theorem term_tc : M.DefinableStep A (InternalTC hM) :=
  term_of_graph (P := InternalClosure M) (by definability)
    fun x _ => ⟨fun h => h ▸ tc_spec hM x, fun h => closure_unique hM.zermelo h (tc_spec hM x)⟩

local macro_rules
  | `(tactic| definability_step) => `(tactic| with_reducible apply term_tc)

private theorem self_mem_tc (x : M) : M.mem x (InternalTC hM x) :=
  (tc_spec hM x).2.1

private theorem mem_tc_of_mem {x y z : M} (h : M.mem x (InternalTC hM y)) (hz : M.mem z x) :
    M.mem z (InternalTC hM y) :=
  (tc_spec hM y).1 x h z hz

private theorem tc_subset {x t : M} (ht : InternalTransitive M t) (hx : M.mem x t) :
    InternalSubset M (InternalTC hM x) t :=
  (tc_spec hM x).2.2 t ht hx

private theorem mem_tc {x z : M} :
    M.mem z (InternalTC hM x) ↔ z = x ∨ ∃ y, M.mem y x ∧ M.mem z (InternalTC hM y) := by
  obtain ⟨s, hs⟩ := zermelo_separate hM.zermelo
    (p := fun z => z = x ∨ ∃ y, M.mem y x ∧ M.mem z (InternalTC hM y)) (by definability)
    (InternalTC hM x)
  have hxs := (hs x).mpr ⟨self_mem_tc hM x, .inl rfl⟩
  refine ⟨fun hz => ((hs z).mp (tc_subset hM (fun z hz w hw => (hs w).mpr
    ⟨mem_tc_of_mem hM ((hs z).mp hz).1 hw, .inr ?_⟩) hxs z hz)).2, ?_⟩
  · obtain rfl | ⟨y, hy, hzy⟩ := ((hs z).mp hz).2
    exacts [⟨w, hw, self_mem_tc hM w⟩, ⟨y, hy, mem_tc_of_mem hM hzy hw⟩]
  · rintro (rfl | ⟨y, hy, hz⟩)
    exacts [self_mem_tc hM z,
      tc_subset hM (tc_spec hM x).1 (mem_tc_of_mem hM (self_mem_tc hM x) hy) z hz]

/-! ### Recursion on membership -/

omit hM
include hZ

/-- The Kuratowski pair of `x` and `y` in `M`, a nonempty model of Zermelo set theory. -/
private noncomputable def InternalOrderedPair (x y : M) : M :=
  InternalPair hZ (InternalPair hZ x x) (InternalPair hZ x y)

private theorem pair_inj {x y z w : M} (h : InternalPair hZ x y = InternalPair hZ z w) :
    x = z ∧ y = w ∨ x = w ∧ y = z := by
  have h1 u : u = x ∨ u = y ↔ u = z ∨ u = w := by simp only [← mem_pair hZ, h]
  grind [h1 x, h1 y, h1 z, h1 w]

private theorem orderedPair_inj {x y z w : M}
    (h : InternalOrderedPair hZ x y = InternalOrderedPair hZ z w) : x = z ∧ y = w := by
  have h1 := @pair_inj _ hZ
  unfold InternalOrderedPair at h
  grind

/-- `f` relates `x` to `y`: the Kuratowski pair of `x` and `y` in `M`, a nonempty model of Zermelo
set theory, is a member of `f`. -/
private def InternalGraphValue (f x y : M) : Prop :=
  M.mem (InternalOrderedPair hZ x y) f

/-- In `M`, a nonempty model of Zermelo set theory, `f` obeys the recursion `H x = F {H y | y ∈ x}`:
whenever `f` relates `x` to `y`, it relates every member of `x` to some set, and `y` is the value
of `F` at the set of all sets to which `f` relates members of `x`. -/
private def InternalAttempt (F : M → M) (f : M) : Prop :=
  ∀ x y, InternalGraphValue hZ f x y → (∀ v, M.mem v x → ∃ w, InternalGraphValue hZ f v w) ∧
    ∃ b, (∀ w, M.mem w b ↔ ∃ v, M.mem v x ∧ InternalGraphValue hZ f v w) ∧ y = F b

/-- In `M`, a nonempty model of Zermelo set theory, some set that obeys the recursion with step `F`
relates `x` to `y`. -/
private def InternalValue (F : M → M) (x y : M) : Prop :=
  ∃ f, InternalAttempt hZ F f ∧ InternalGraphValue hZ f x y

local macro_rules
  | `(tactic| definability_step) => `(tactic| delta InternalOrderedPair InternalGraphValue
      InternalAttempt InternalValue)

private theorem def_value {F : M → M} (hF : M.DefinableStep A F) :
    M.Definable A fun v : Fin 2 → M => InternalValue hZ F (v 0) (v 1) := by
  repeat' first | apply hF | definability_step

private theorem value_unique {F : M → M} {x y z : M} (hy : InternalValue hZ F x y)
    (hz : InternalValue hZ F x z) : y = z := by
  obtain ⟨f, hf, hy⟩ := hy
  obtain ⟨g, hg, hz⟩ := hz
  suffices ∀ x y z, InternalGraphValue hZ f x y → InternalGraphValue hZ g x z → y = z from
    this x y z hy hz
  refine zermelo_induction hZ (by definability) fun x ih y z hy hz => ?_
  obtain ⟨hfv, b, hb, rfl⟩ := hf x y hy
  obtain ⟨hgv, c, hc, rfl⟩ := hg x z hz
  congr 1
  refine zermelo_extensionality hZ fun w => (hb w).trans (.trans (exists_congr fun v =>
    and_congr_right fun hv => ?_) (hc w).symm)
  obtain ⟨s, hs⟩ := hfv v hv
  obtain ⟨t, ht⟩ := hgv v hv
  exact ⟨fun h => ih v hv w t h ht ▸ ht, fun h => ih v hv s w hs h ▸ hs⟩

omit hZ
include hM

private theorem value_exists {F : M → M} (hF : M.DefinableStep Set.univ F) :
    ∀ x, ∃ y, InternalValue hM.zermelo F x y := by
  have hV := def_value hM.zermelo hF
  refine zermelo_induction hM.zermelo
    (def_exists (def_reindex hV ![Sum.inl (), Sum.inr ()])) fun x ih => ?_
  by_contra hx
  have hu {x y z} := @value_unique _ hM.zermelo F x y z
  obtain ⟨G, hG⟩ := zf_replace hM (p := fun t q => ∃ z, InternalValue hM.zermelo F t z ∧
      q = InternalOrderedPair hM.zermelo t z)
    (def_exists (def_and (def_reindex hV ![Sum.inl 0, Sum.inr ()]) (by definability)))
    (fun t _ _ ⟨z, hz, h⟩ ⟨w, hw, h'⟩ => by rw [h, h', hu hz hw]) (InternalTC hM x)
  obtain ⟨b, hb⟩ := zf_replace hM hV (fun _ _ _ h h' => hu h' h) x
  let f := InternalBinaryUnion hM.zermelo G (InternalPair hM.zermelo
    (InternalOrderedPair hM.zermelo x (F b)) (InternalOrderedPair hM.zermelo x (F b)))
  have hf t z : InternalGraphValue hM.zermelo f t z ↔
      M.mem t (InternalTC hM x) ∧ InternalValue hM.zermelo F t z ∨ t = x ∧ z = F b := by
    simp only [f, InternalGraphValue, mem_binaryUnion, mem_singleton, hG]
    grind [orderedPair_inj]
  have hfv {v} (hv : M.mem v (InternalTC hM x)) {u} (hu : InternalValue hM.zermelo F v u) w :
      InternalGraphValue hM.zermelo f v w ↔ InternalValue hM.zermelo F v w :=
    (hf v w).trans ⟨fun h => h.elim And.right fun h => (hx ⟨u, h.1 ▸ hu⟩).elim,
      fun h => .inl ⟨hv, h⟩⟩
  refine hx ⟨F b, f, fun t z h => ?_, (hf x _).mpr (.inr ⟨rfl, rfl⟩)⟩
  obtain ⟨ht, g, hg, htz⟩ | ⟨rfl, rfl⟩ := (hf t z).mp h
  · obtain ⟨hgv, c, hc, rfl⟩ := hg t z htz
    have h1 v hv : M.mem v (InternalTC hM x) := mem_tc_of_mem hM ht hv
    refine ⟨fun v hv => (hgv v hv).imp fun w hw => (hfv (h1 v hv) ⟨g, hg, hw⟩ w).mpr ⟨g, hg, hw⟩,
      c, fun w => (hc w).trans (exists_congr fun v => and_congr_right fun hv => ?_), rfl⟩
    obtain ⟨u, hu'⟩ := hgv v hv
    rw [hfv (h1 v hv) ⟨g, hg, hu'⟩]
    exact ⟨fun h => ⟨g, hg, h⟩, fun h => hu ⟨g, hg, hu'⟩ h ▸ hu'⟩
  · have h1 v hv : M.mem v (InternalTC hM t) := mem_tc_of_mem hM (self_mem_tc hM t) hv
    exact ⟨fun v hv => (ih v hv).imp fun w hw => (hfv (h1 v hv) hw w).mpr hw, b, fun w =>
      (hb w).trans (exists_congr fun v => and_congr_right fun hv =>
        ((ih v hv).elim fun u hu => hfv (h1 v hv) hu w).symm), rfl⟩

/-- Let `M` be a nonempty model of ZF, and let `F` map the functions definable with parameters to
functions definable with parameters. Then some `H` satisfies `H x = F {H y | y ∈ x}` for all `x`,
and `H x = y` holds exactly when some set that obeys the recursion with step `F` relates `x` to
`y`. -/
private theorem exists_recursion {F : M → M} (hF : M.DefinableStep Set.univ F) :
    ∃ H : M → M, (∀ x y, H x = y ↔ InternalValue hM.zermelo F x y) ∧
      ∀ x, ∃ b, (∀ z, M.mem z b ↔ ∃ y, M.mem y x ∧ H y = z) ∧ H x = F b := by
  choose H hH using value_exists hM hF
  have h x y : H x = y ↔ InternalValue hM.zermelo F x y :=
    ⟨fun h => h ▸ hH x, value_unique hM.zermelo (hH x)⟩
  refine ⟨H, h, fun x => ?_⟩
  obtain ⟨f, hf, hx⟩ := hH x
  obtain ⟨hfv, b, hb, he⟩ := hf x _ hx
  refine ⟨b, fun z => (hb z).trans (exists_congr fun y => and_congr_right fun hy => ?_), he⟩
  obtain ⟨w, hw⟩ := hfv y hy
  exact ⟨fun hz => (h y z).mpr ⟨f, hf, hz⟩, fun hz => hz ▸ (h y w).mpr ⟨f, hf, hw⟩ ▸ hw⟩

/-! ### Singleton chains and the inner model -/

omit hM

/-- `x` has at most one member in the sense of `M`. -/
private def InternalThin (M : MembershipStructure.{u}) (x : M) : Prop :=
  ∀ y z, M.mem y x → M.mem z x → y = z

/-- `x` is a singleton chain in the sense of `M`: a member of a transitive set whose members have at
most one member each. -/
private def InternalChain (M : MembershipStructure.{u}) (x : M) : Prop :=
  ∃ t, InternalTransitive M t ∧ M.mem x t ∧ ∀ y, M.mem y t → InternalThin M y

/-- `x` is a transitive set of transitive sets in the sense of `M`. -/
private def InternalOrdinal (M : MembershipStructure.{u}) (x : M) : Prop :=
  InternalTransitive M x ∧ ∀ y, M.mem y x → InternalTransitive M y

/-- `t` is a transitive set that omits some singleton chain, in the sense of `M`. -/
private def ChainClass (M : MembershipStructure.{u}) (t : M) : Prop :=
  InternalTransitive M t ∧ ∃ c, InternalChain M c ∧ ¬M.mem c t

/-- The inner model: the members of the transitive sets that omit some singleton chain, in the sense
of `M`. -/
private def ChainUniverse (M : MembershipStructure.{u}) : Set M :=
  {x | ∃ t, ChainClass M t ∧ M.mem x t}

local macro_rules
  | `(tactic| definability_step) => `(tactic| delta InternalThin InternalChain InternalOrdinal
      ChainClass)

private theorem def_chainUniverse (hf : M.DefinableTerm A f) :
    M.Definable A fun v => f v ∈ ChainUniverse M :=
  def_exists (p := fun t v => ChainClass M t ∧ M.mem (f v) t)
    (def_and (by definability) (term_mem (term_reindex hf _) (term_var _)))

include hZ

private theorem chain_cases {x : M} (hx : InternalChain M x) :
    x = InternalEmpty hZ ∨ ∃ y, InternalChain M y ∧ x = InternalPair hZ y y := by
  obtain ⟨t, ht, hxt, hh⟩ := hx
  by_cases he : ∃ y, M.mem y x
  · obtain ⟨y, hy⟩ := he
    refine .inr ⟨y, ⟨t, ht, ht x hxt y hy, hh⟩, zermelo_extensionality hZ fun z => ?_⟩
    exact ⟨fun hz => (mem_singleton hZ).mpr (hh x hxt z y hz hy),
      fun h => (mem_singleton hZ).mp h ▸ hy⟩
  · exact .inl (zermelo_extensionality hZ fun y =>
      iff_of_false (fun h => he ⟨y, h⟩) (mem_empty hZ y))

private theorem chain_singleton {x : M} (hx : InternalChain M x) :
    InternalChain M (InternalPair hZ x x) := by
  obtain ⟨t, ht, hxt, hh⟩ := hx
  let s := InternalPair hZ x x
  have hs z : M.mem z s ↔ z = x := mem_singleton hZ
  have hu z : M.mem z (InternalBinaryUnion hZ t (InternalPair hZ s s)) ↔ M.mem z t ∨ z = s := by
    rw [mem_binaryUnion, mem_singleton]
  refine ⟨_, fun z hz w hw => (hu w).mpr (.inl ?_), (hu s).mpr (.inr rfl), fun z hz => ?_⟩ <;>
    obtain hz | rfl := (hu z).mp hz
  · exact ht z hz w hw
  · exact (hs w).mp hw ▸ hxt
  · exact hh z hz
  · exact fun y z hy hz => ((hs y).mp hy).trans ((hs z).mp hz).symm

private theorem chain_empty : InternalChain M (InternalEmpty hZ) := by
  have h y : M.mem y (InternalPair hZ (InternalEmpty hZ) (InternalEmpty hZ)) →
      ∀ z, ¬M.mem z y := fun hy => (mem_singleton hZ).mp hy ▸ mem_empty hZ
  exact ⟨_, fun y hy z hz => (h y hy z hz).elim, (mem_singleton hZ).mpr rfl,
    fun y hy z _ hz => (h y hy z hz).elim⟩

private theorem chainClass_power {t : M} (ht : ChainClass M t) :
    ChainClass M (InternalPower hZ t) := by
  obtain ⟨ht, c, hc, hct⟩ := ht
  refine ⟨fun z hz w hw => (mem_power hZ).mpr (ht w ((mem_power hZ).mp hz w hw)),
    _, chain_singleton hZ hc, fun h => hct ((mem_power hZ).mp h c ((mem_singleton hZ).mpr rfl))⟩

private theorem mem_of_subset {x t : M} (ht : ChainClass M t) (hx : InternalSubset M x t) :
    x ∈ ChainUniverse M :=
  ⟨_, chainClass_power hZ ht, (mem_power hZ).mpr hx⟩

omit hZ in
private theorem universe_transitive {x y : M} (hxy : M.mem x y) :
    y ∈ ChainUniverse M → x ∈ ChainUniverse M
  | ⟨t, ht, hy⟩ => ⟨t, ht, ht.1 y hy x hxy⟩

private theorem universe_subset {x y : M} (hxy : InternalSubset M x y) :
    y ∈ ChainUniverse M → x ∈ ChainUniverse M
  | ⟨_, ht, hy⟩ => mem_of_subset hZ ht fun z hz => ht.1 y hy z (hxy z hz)

private theorem chainClass_ordinal {x : M} (hx : InternalOrdinal M x) : ChainClass M x :=
  ⟨hx.1, _, chain_singleton hZ (chain_singleton hZ (chain_empty hZ)), fun hs =>
    empty_ne_singleton hZ _ ((mem_singleton hZ).mp (hx.2 _ hs _ ((mem_singleton hZ).mpr rfl) _
      ((mem_singleton hZ).mpr rfl)))⟩

private theorem universe_ordinals {x : M} (hx : M.IsInternalOrdinal x) : x ∈ ChainUniverse M :=
  mem_of_subset hZ (chainClass_ordinal hZ ⟨fun y hy z hz => hx.1 z y hz hy,
    fun y hy z hz w hw => hx.2 y hy w z hw hz⟩) fun _ h => h

private theorem universe_union {x : M} : x ∈ ChainUniverse M → InternalUnion hZ x ∈ ChainUniverse M
  | ⟨_, ht, hx⟩ => mem_of_subset hZ ht fun z hz =>
    let ⟨y, hy, hzy⟩ := (mem_union hZ).mp hz
    ht.1 y (ht.1 x hx y hy) z hzy

private theorem universe_power {x : M} : x ∈ ChainUniverse M → InternalPower hZ x ∈ ChainUniverse M
  | ⟨_, ht, hx⟩ => mem_of_subset hZ (chainClass_power hZ ht) fun _ hz =>
    (mem_power hZ).mpr fun y hy => ht.1 x hx y ((mem_power hZ).mp hz y hy)

omit hZ
include hM

private theorem chain_cover (c : M) : ∀ d, InternalChain M d → M.mem c (InternalTC hM d) → c ≠ d →
    M.mem (InternalPair hM.zermelo c c) (InternalTC hM d) := by
  refine zermelo_induction hM.zermelo (by definability) fun d ih hd hcd hne => ?_
  obtain ⟨e, he, hce⟩ := ((mem_tc hM).mp hcd).resolve_left hne
  obtain rfl | ⟨y, hy, rfl⟩ := chain_cases hM.zermelo hd
  · exact (mem_empty hM.zermelo e he).elim
  · obtain rfl := (mem_singleton _).mp he
    by_cases h : c = e
    · exact h ▸ self_mem_tc hM _
    · exact (mem_tc hM).mpr (.inr ⟨e, he, ih e he hy hce h⟩)

private theorem empty_mem_tc : ∀ x, M.mem (InternalEmpty hM.zermelo) (InternalTC hM x) := by
  refine zermelo_induction hM.zermelo (by definability) fun x ih => (mem_tc hM).mpr ?_
  by_cases h : ∃ y, M.mem y x
  · exact .inr (h.imp fun y hy => ⟨hy, ih y hy⟩)
  · exact .inl (zermelo_extensionality hM.zermelo fun y =>
      iff_of_false (mem_empty _ y) fun hy => h ⟨y, hy⟩)

/-- In a nonempty model of ZF, of any two singleton chains one belongs to the least transitive set
that has the other as a member. -/
private theorem chain_total : ∀ c, InternalChain M c → ∀ d, InternalChain M d →
    M.mem c (InternalTC hM d) ∨ M.mem d (InternalTC hM c) := by
  refine zermelo_induction hM.zermelo (by definability) fun c ih hc d hd => ?_
  obtain rfl | ⟨y, hy, rfl⟩ := chain_cases hM.zermelo hc
  · exact .inl (empty_mem_tc hM d)
  · have hyc : M.mem y (InternalPair hM.zermelo y y) := (mem_singleton _).mpr rfl
    obtain h | h := ih y hyc hy d hd
    · by_cases he : y = d
      · exact .inr ((mem_tc hM).mpr (.inr ⟨y, hyc, he ▸ self_mem_tc hM y⟩))
      · exact .inl (chain_cover hM y d hd h he)
    · exact .inr ((mem_tc hM).mpr (.inr ⟨y, hyc, h⟩))

private theorem chainClass_union {s t : M} (hs : ChainClass M s) (ht : ChainClass M t) :
    ChainClass M (InternalBinaryUnion hM.zermelo s t) := by
  obtain ⟨hs, c, hc, hcs⟩ := hs
  obtain ⟨ht, d, hd, hdt⟩ := ht
  refine ⟨fun z hz w hw => ?_, ?_⟩
  · rw [mem_binaryUnion] at hz ⊢
    exact hz.imp (fun h => hs z h w hw) fun h => ht z h w hw
  · obtain h | h := chain_total hM c hc d hd
    · exact ⟨d, hd, fun hu => ((mem_binaryUnion _).mp hu).elim
        (fun hds => hcs (tc_subset hM hs hds c h)) hdt⟩
    · exact ⟨c, hc, fun hu => ((mem_binaryUnion _).mp hu).elim hcs
        fun hct => hdt (tc_subset hM ht hct d h)⟩

private theorem universe_pair {x y : M} (hx : x ∈ ChainUniverse M) (hy : y ∈ ChainUniverse M) :
    InternalPair hM.zermelo x y ∈ ChainUniverse M := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine mem_of_subset hM.zermelo (chainClass_union hM hs ht) fun z hz => ?_
  rw [mem_binaryUnion]
  obtain rfl | rfl := (mem_pair _).mp hz
  exacts [.inl hx, .inr hy]

private theorem universe_inductive : ∃ w ∈ ChainUniverse M, (∃ e, (∀ z, ¬M.mem z e) ∧ M.mem e w) ∧
    ∀ x, M.mem x w → ∃ y, (∀ z, M.mem z y ↔ M.mem z x ∨ z = x) ∧ M.mem y w := by
  obtain ⟨w, ⟨e, he, hew⟩, hw⟩ := (realize_infinitySentence M).mp
    (hM.zermelo.2.realize_of_mem _ infinitySentence_mem_zermeloTheory)
  have hd := zermelo_separate hM.zermelo (p := InternalOrdinal M) (by definability)
  obtain ⟨o, ho⟩ := hd w
  obtain ⟨t, ht⟩ := hd (InternalTC hM o)
  refine ⟨o, mem_of_subset hM.zermelo (t := t) (chainClass_ordinal hM.zermelo
      ⟨fun z hz y hy => ?_, fun y hy => ((ht y).mp hy).2.1⟩) fun z hz => (ht z).mpr
        ⟨mem_tc_of_mem hM (self_mem_tc hM o) hz, ((ho z).mp hz).2⟩,
    ⟨e, he, (ho e).mpr ⟨hew, fun y hy => (he y hy).elim, fun y hy => (he y hy).elim⟩⟩,
    fun x hx => ?_⟩
  · obtain ⟨hzt, hz, hzy⟩ := (ht z).mp hz
    exact (ht y).mpr ⟨mem_tc_of_mem hM hzt hy, hzy y hy, fun u hu => hzy u (hz y hy u hu)⟩
  · obtain ⟨hxw, hx, hxy⟩ := (ho x).mp hx
    obtain ⟨y, hy, hyw⟩ := hw x hxw
    refine ⟨y, hy, (ho y).mpr ⟨hyw, fun z hz u hu => (hy u).mpr (.inl ?_), fun z hz => ?_⟩⟩
    · exact ((hy z).mp hz).elim (fun h => hx z h u hu) fun h => h ▸ hu
    · exact ((hy z).mp hz).elim (hxy z) fun h => h ▸ hx

private theorem exists_set_of_chains : ∃ C, ∀ x, InternalChain M x → M.mem x C := by
  let hz := hM.zermelo
  have hF : M.DefinableStep Set.univ fun b => InternalPower hz (InternalUnion hz b) :=
    fun _ _ h => term_power hz (term_union hz h)
  obtain ⟨H, hH, hrec⟩ := exists_recursion hM hF
  have hmem x z : M.mem z (H x) ↔ ∀ w, M.mem w z → ∃ y, M.mem y x ∧ M.mem w (H y) := by
    obtain ⟨b, hb, he⟩ := hrec x
    simp only [he, mem_power, mem_union, hb]
    grind
  obtain ⟨w, ⟨e, he, hew⟩, hw⟩ := (realize_infinitySentence M).mp
    (hz.2.realize_of_mem _ infinitySentence_mem_zermeloTheory)
  obtain ⟨B, hB⟩ := zf_replace hM (def_value hz hF) (fun _ _ _ h h' => value_unique hz h' h) w
  simp only [← hH] at hB
  have hC x : M.mem x (InternalUnion hz B) ↔ ∃ n, M.mem n w ∧ M.mem x (H n) := by
    simp only [mem_union, hB]
    grind
  refine ⟨InternalUnion hz B, zermelo_induction hz (by definability) fun x ih hx => ?_⟩
  simp only [hC] at ih ⊢
  obtain rfl | ⟨y, hy, rfl⟩ := chain_cases hz hx
  · exact ⟨e, hew, (hmem _ _).mpr fun z h => (mem_empty hz z h).elim⟩
  · obtain ⟨n, hn, hyn⟩ := ih y ((mem_singleton hz).mpr rfl) hy
    obtain ⟨m, hm, hmw⟩ := hw n hn
    refine ⟨m, hmw, (hmem _ _).mpr fun z h =>
      ⟨n, (hm n).mpr (.inr rfl), (mem_singleton hz).mp h ▸ hyn⟩⟩

/-! ### A copy of the model without singleton chains -/

omit hM
include hZ

/-- No member of `x` has a member, in the sense of `M`. -/
private def InternalSmall (M : MembershipStructure.{u}) (x : M) : Prop :=
  ∀ y, M.mem y x → ∀ z, ¬M.mem z y

/-- The union of `b` and the set of the sets none of whose members has a member, in `M`, a nonempty
model of Zermelo set theory. -/
private noncomputable def InternalCodeStep (b : M) : M :=
  InternalBinaryUnion hZ (InternalPower hZ (InternalPower hZ (InternalEmpty hZ))) b

private theorem mem_codeStep {b z : M} :
    M.mem z (InternalCodeStep hZ b) ↔ InternalSmall M z ∨ M.mem z b := by
  simp only [InternalCodeStep, mem_binaryUnion, mem_power, InternalSmall, mem_empty hZ, imp_false]

private theorem codeStep_definable : M.DefinableStep A (InternalCodeStep hZ) := fun _ _ h =>
  term_union hZ (term_pair hZ (term_power hZ (term_power hZ (term_empty hZ))) h)

/-- The code of `x` in `M`, a nonempty model of ZF. Its members are the codes of the members of `x`
and the sets none of whose members has a member. -/
private noncomputable def InternalCode (hM : M.Models zfTheory) : M → M :=
  (exists_recursion hM (codeStep_definable hM.zermelo)).choose

omit hZ
include hM

private theorem code_eq_iff {x y : M} :
    InternalCode hM x = y ↔ InternalValue hM.zermelo (InternalCodeStep hM.zermelo) x y :=
  (exists_recursion hM (codeStep_definable hM.zermelo)).choose_spec.1 x y

private theorem code_rec (x : M) : ∃ b, (∀ z, M.mem z b ↔ ∃ y, M.mem y x ∧ InternalCode hM y = z) ∧
    InternalCode hM x = InternalCodeStep hM.zermelo b :=
  (exists_recursion hM (codeStep_definable hM.zermelo)).choose_spec.2 x

private theorem mem_code {x z : M} : M.mem z (InternalCode hM x) ↔
    InternalSmall M z ∨ ∃ y, M.mem y x ∧ InternalCode hM y = z := by
  obtain ⟨b, hb, he⟩ := code_rec hM x
  rw [he, mem_codeStep, hb]

private theorem term_code : M.DefinableStep A (InternalCode hM) :=
  term_of_graph (def_value _ (codeStep_definable _)) fun _ _ => code_eq_iff hM

local macro_rules
  | `(tactic| definability_step) => `(tactic| first
    | with_reducible apply term_code
    | delta InternalSmall)

private theorem code_not_thin (x : M) : ¬InternalThin M (InternalCode hM x) := fun h =>
  empty_ne_singleton hM.zermelo _ (h _ (InternalPair hM.zermelo _ _)
    ((mem_code hM).mpr (.inl fun y hy => (mem_empty hM.zermelo y hy).elim))
    ((mem_code hM).mpr (.inl fun _ hy => (mem_singleton hM.zermelo).mp hy ▸
      mem_empty hM.zermelo)))

private theorem code_not_small (x : M) : ¬InternalSmall M (InternalCode hM x) := fun h =>
  code_not_thin hM x fun y z hy hz => zermelo_extensionality hM.zermelo fun w =>
    iff_of_false (h y hy w) (h z hz w)

private theorem code_injective : Function.Injective (InternalCode hM) := by
  suffices ∀ x y, InternalCode hM x = InternalCode hM y → x = y from fun x y h => this x y h
  have h {x y z : M} (he : InternalCode hM x = InternalCode hM y) (hz : M.mem z x) :
      ∃ w, M.mem w y ∧ InternalCode hM w = InternalCode hM z :=
    ((mem_code hM).mp (he ▸ (mem_code hM).mpr (.inr ⟨z, hz, rfl⟩))).resolve_left
      (code_not_small hM z)
  refine zermelo_induction hM.zermelo (by definability) fun x ih y he =>
    zermelo_extensionality hM.zermelo fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨w, hw, hwz⟩ := h he hz
    exact ih z hz w hwz.symm ▸ hw
  · obtain ⟨w, hw, hwz⟩ := h he.symm hz
    exact ih w hw z hwz ▸ hw

private theorem code_mem_code {x y : M} :
    M.mem (InternalCode hM x) (InternalCode hM y) ↔ M.mem x y :=
  (mem_code hM).trans ⟨fun h => (h.resolve_left (code_not_small hM x)).elim fun _ h =>
    code_injective hM h.2 ▸ h.1, fun h => .inr ⟨x, h, rfl⟩⟩

private theorem exists_code_class (x : M) : ∃ t, ChainClass M t ∧
    ∀ y, M.mem y (InternalTC hM x) → M.mem (InternalCode hM y) t := by
  let hz := hM.zermelo
  let s := InternalPair hz (InternalEmpty hz) (InternalEmpty hz)
  have hs : InternalChain M (InternalPair hz s s) :=
    chain_singleton hz (chain_singleton hz (chain_empty hz))
  obtain ⟨B, hB⟩ := zf_replace hM (p := fun y z => InternalCode hM y = z) (by definability)
    (fun _ _ _ h h' => h' ▸ h ▸ rfl) (InternalTC hM x)
  refine ⟨InternalCodeStep hz B, ⟨fun z hz' w hw => (mem_codeStep hz).mpr ?_, _, hs, fun h => ?_⟩,
    fun y hy => (mem_codeStep hz).mpr (.inr ((hB _).mpr ⟨y, hy, rfl⟩))⟩
  · obtain h | h := (mem_codeStep hz).mp hz'
    · exact .inl fun y hy => (h w hw y hy).elim
    · obtain ⟨y, hy, rfl⟩ := (hB z).mp h
      exact ((mem_code hM).mp hw).imp id fun ⟨v, hv, h⟩ =>
        (hB w).mpr ⟨v, mem_tc_of_mem hM hy hv, h⟩
  · obtain h | h := (mem_codeStep hz).mp h
    · exact h s ((mem_singleton hz).mpr rfl) _ ((mem_singleton hz).mpr rfl)
    · obtain ⟨y, -, h⟩ := (hB _).mp h
      obtain ⟨t, -, ht, hh⟩ := hs
      exact code_not_thin hM y (h ▸ hh _ ht)

private theorem code_mem_universe (x : M) : InternalCode hM x ∈ ChainUniverse M :=
  (exists_code_class hM x).imp fun _ h => ⟨h.1, h.2 x (self_mem_tc hM x)⟩

private theorem exists_code_graph {x : M} (hx : x ∈ ChainUniverse M) : ∃ g ∈ ChainUniverse M,
    ∀ v w, InternalGraphValue hM.zermelo g v w ↔
      M.mem v (InternalTC hM x) ∧ InternalCode hM v = w := by
  let hz := hM.zermelo
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hxt⟩ := exists_code_class hM x
  obtain ⟨g, hg⟩ := zf_replace hM
    (p := fun v p => p = InternalOrderedPair hz v (InternalCode hM v)) (by definability)
    (fun _ _ _ h h' => h'.trans h.symm) (InternalTC hM x)
  have hst := chainClass_power hz (chainClass_power hz (chainClass_union hM hs ht))
  refine ⟨g, mem_of_subset hz hst fun p hp => ?_, fun v w => (hg _).trans
    ⟨fun ⟨u, hu, h⟩ => ?_, fun ⟨hv, h⟩ => ⟨v, hv, h ▸ rfl⟩⟩⟩
  · obtain ⟨v, hv, rfl⟩ := (hg p).mp hp
    have h1 := tc_subset hM hs.1 hxs v hv
    have h2 := hxt v hv
    simp only [InternalOrderedPair, mem_power, mem_pair, mem_binaryUnion]
    grind [mem_pair]
  · obtain ⟨rfl, rfl⟩ := orderedPair_inj hz h
    exact ⟨hu, rfl⟩

/-! ### The inner model and its ambient model -/

omit hM
include hZ

private theorem universe_ext {x : ChainUniverse M} {y : M}
    (h : ∀ z : ChainUniverse M, M.mem z x ↔ M.mem z y) (hy : ∀ z, M.mem z y → z ∈ ChainUniverse M) :
    x.val = y :=
  zermelo_extensionality hZ fun z => ⟨fun hz => (h ⟨z, universe_transitive hz x.2⟩).mp hz,
    fun hz => (h ⟨z, hy z hz⟩).mpr hz⟩

variable (hN : (M.restrict (ChainUniverse M)).Models zermeloTheory)

private theorem restrict_pair (x y : ChainUniverse M) :
    (InternalPair hN x y).val = InternalPair hZ x.val y.val := by
  refine universe_ext hZ (fun z => ?_) fun z hz => ?_
  · exact (mem_pair hN).trans (.trans (or_congr Subtype.ext_iff Subtype.ext_iff) (mem_pair hZ).symm)
  · obtain rfl | rfl := (mem_pair hZ).mp hz
    exacts [x.2, y.2]

private theorem restrict_graphValue (f x y : ChainUniverse M) :
    InternalGraphValue hN f x y ↔ InternalGraphValue hZ f.val x.val y.val := by
  change M.mem (InternalPair hN _ _).val f.val ↔ _
  rw [restrict_pair hZ hN, restrict_pair hZ hN, restrict_pair hZ hN]
  rfl

private theorem graphValue_universe {f x y : M} (hf : f ∈ ChainUniverse M)
    (h : InternalGraphValue hZ f x y) : x ∈ ChainUniverse M ∧ y ∈ ChainUniverse M := by
  have hp := universe_transitive ((mem_pair hZ).mpr (.inr rfl)) (universe_transitive h hf)
  exact ⟨universe_transitive ((mem_pair hZ).mpr (.inl rfl)) hp,
    universe_transitive ((mem_pair hZ).mpr (.inr rfl)) hp⟩

omit hZ in
private theorem restrict_small (x : ChainUniverse M) :
    InternalSmall (M.restrict (ChainUniverse M)) x ↔ InternalSmall M x.val :=
  ⟨fun h y hy z hz => have hy' := universe_transitive hy x.2
    h ⟨y, hy'⟩ hy ⟨z, universe_transitive hz hy'⟩ hz, fun h y hy z => h y.val hy z.val⟩

omit hZ
include hM

private theorem small_universe {x : M} (hx : InternalSmall M x) : x ∈ ChainUniverse M :=
  universe_transitive ((mem_code hM).mpr (.inl hx)) (code_mem_universe hM x)

private theorem restrict_codeStep (b : ChainUniverse M) :
    (InternalCodeStep hN b).val = InternalCodeStep hM.zermelo b.val :=
  universe_ext hM.zermelo (fun z => (mem_codeStep hN).trans
      (.trans (or_congr (restrict_small z) Iff.rfl) (mem_codeStep _).symm))
    fun _ hz => ((mem_codeStep _).mp hz).elim (small_universe hM) fun h => universe_transitive h b.2

private theorem restrict_value (x y : ChainUniverse M) :
    InternalValue hN (InternalCodeStep hN) x y ↔ InternalCode hM x.val = y.val := by
  let hz := hM.zermelo
  have hv := restrict_graphValue hz hN
  constructor
  · rintro ⟨f, hf, hxy⟩
    refine (code_eq_iff hM).mpr ⟨f.val, fun u v huv => ?_, (hv f x y).mp hxy⟩
    obtain ⟨hu, hv'⟩ := graphValue_universe hz f.2 huv
    obtain ⟨h1, b, hb, he⟩ := hf ⟨u, hu⟩ ⟨v, hv'⟩ ((hv _ _ _).mpr huv)
    refine ⟨fun w hw => (h1 ⟨w, universe_transitive hw hu⟩ hw).elim fun z hz =>
        ⟨z.val, (hv _ _ _).mp hz⟩, b.val, fun w => ⟨fun hw => ?_, fun ⟨z, hz', hw⟩ => ?_⟩,
      (congrArg Subtype.val he).trans (restrict_codeStep hM hN b)⟩
    · obtain ⟨z, hz', h⟩ := (hb ⟨w, universe_transitive hw b.2⟩).mp hw
      exact ⟨z.val, hz', (hv _ _ _).mp h⟩
    · obtain ⟨h1, h2⟩ := graphValue_universe hz f.2 hw
      exact (hb ⟨w, h2⟩).mpr ⟨⟨z, h1⟩, hz', (hv _ _ _).mpr hw⟩
  · intro he
    obtain ⟨g, hgU, hg⟩ := exists_code_graph hM x.2
    have hg' (v w : ChainUniverse M) := (hv ⟨g, hgU⟩ v w).trans (hg v w)
    refine ⟨⟨g, hgU⟩, fun v w hvw => ?_, (hg' x y).mpr ⟨self_mem_tc hM _, he⟩⟩
    obtain ⟨hvx, hvw⟩ := (hg' v w).mp hvw
    obtain ⟨b, hb, hvb⟩ := code_rec hM v.val
    have hbU : b ∈ ChainUniverse M := universe_subset hz (y := InternalCode hM v.val)
      (fun z h => hvb ▸ (mem_codeStep hz).mpr (.inr h)) (code_mem_universe hM _)
    refine ⟨fun z hz' => ⟨⟨_, code_mem_universe hM z.val⟩,
        (hg' _ _).mpr ⟨mem_tc_of_mem hM hvx hz', rfl⟩⟩, ⟨b, hbU⟩, fun z => (hb z).trans
      ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, universe_transitive hu v.2⟩, hu,
        (hg' _ _).mpr ⟨mem_tc_of_mem hM hvx hu, h⟩⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, ((hg' _ _).mp h).2⟩⟩,
      Subtype.ext ((hvw.symm.trans hvb).trans (restrict_codeStep hM hN ⟨b, hbU⟩).symm)⟩

/-- In the sense of `M`, `x` belongs to a set `t` such that the members of every member of `t` are
all the sets none of whose members has a member and some members of `t`. -/
private def InternalTower (M : MembershipStructure.{u}) (x : M) : Prop :=
  ∃ t, M.mem x t ∧ ∀ y, M.mem y t → ∀ z, (InternalSmall M z → M.mem z y) ∧
    (M.mem z y → InternalSmall M z ∨ M.mem z t)

local macro_rules
  | `(tactic| definability_step) => `(tactic| delta InternalTower)

private theorem restrict_tower (x : ChainUniverse M) :
    InternalTower (M.restrict (ChainUniverse M)) x ↔ ∃ y, InternalCode hM y = x.val := by
  let hz := hM.zermelo
  constructor
  · rintro ⟨t, hxt, ht⟩
    suffices ∀ x, M.mem x t.val → ∃ y, InternalCode hM y = x from this x.val hxt
    refine zermelo_induction hz (by definability) fun x ih hx => ?_
    have hxU := universe_transitive hx t.2
    obtain ⟨b, hb⟩ := zf_replace hM (p := fun z y => InternalCode hM y = z) (by definability)
      (fun _ _ _ h h' => code_injective hM (h'.trans h.symm)) x
    refine ⟨b, zermelo_extensionality hz fun z => (mem_code hM).trans ⟨fun h => ?_, fun hz' => ?_⟩⟩
    · obtain h | ⟨y, hy, h⟩ := h
      · exact (ht ⟨x, hxU⟩ hx ⟨z, small_universe hM h⟩).1 ((restrict_small _).mpr h)
      · obtain ⟨w, hw, h'⟩ := (hb y).mp hy
        exact h ▸ h' ▸ hw
    · obtain h | h := (ht ⟨x, hxU⟩ hx ⟨z, universe_transitive hz' hxU⟩).2 hz'
      · exact .inl ((restrict_small _).mp h)
      · exact .inr ((ih z hz' h).imp fun y hy => ⟨(hb y).mpr ⟨z, hz', hy⟩, hy⟩)
  · rintro ⟨y, hy⟩
    obtain ⟨t, ht, hyt⟩ := exists_code_class hM y
    obtain ⟨B, hB⟩ := zf_replace hM (p := fun y z => InternalCode hM y = z) (by definability)
      (fun _ _ _ h h' => h' ▸ h ▸ rfl) (InternalTC hM y)
    refine ⟨⟨B, mem_of_subset hz ht fun z hz => ?_⟩, (hB _).mpr ⟨y, self_mem_tc hM y, hy⟩,
      fun w hw z => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := (hB z).mp hz
      exact hyt w hw
    · obtain ⟨v, hv, h⟩ := (hB _).mp hw
      have hw' : M.mem z.val w.val ↔ _ := h ▸ mem_code hM
      exact ⟨fun h => hw'.mpr (.inl ((restrict_small z).mp h)), fun h => (hw'.mp h).imp
        (restrict_small z).mpr fun ⟨u, hu, h⟩ => (hB _).mpr ⟨u, mem_tc_of_mem hM hv hu, h⟩⟩

omit hM

/-- Bounds the quantifiers of a formula by `δ`, a formula in one variable without parameters. -/
private def relativize (δ : MembershipFormula Unit) {α : Type} : {k : ℕ} →
    setMembershipLanguage.BoundedFormula α k → setMembershipLanguage.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t s => .equal t s
  | _, .rel r ts => .rel r ts
  | _, .imp p q => .imp (relativize δ p) (relativize δ q)
  | k, .all p => .all ((BoundedFormula.relabel (fun _ => Sum.inr (Fin.last k)) δ).imp
      (relativize δ p))

private theorem realize_relativize {D : Set M} {δ : MembershipFormula Unit}
    (hδ : ∀ x, x ∈ D ↔ M.Realize δ fun _ => x) (φ : MembershipFormula α) (v : α → D) :
    M.Realize (relativize δ φ) (Subtype.val ∘ v) ↔ (M.restrict D).Realize φ v := by
  let := M.str
  suffices ∀ {k} (p : setMembershipLanguage.BoundedFormula α k) (w : Fin k → D),
      (relativize δ p).Realize (Subtype.val ∘ v) (Subtype.val ∘ w) ↔
        @BoundedFormula.Realize _ D (M.restrict D).str _ _ p v w by
    have h := this φ default
    rwa [Subsingleton.elim (Subtype.val ∘ default) default] at h
  intro k p w
  have ht {k : ℕ} (t : setMembershipLanguage.Term (α ⊕ Fin k)) (w : Fin k → D) :
      t.realize (Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ w)) =
        (@Term.realize _ D (M.restrict D).str _ (Sum.elim v w) t).val := by
    rcases t with (i | i) | f
    exacts [rfl, rfl, Empty.elim f]
  induction p with
  | falsum => rfl
  | equal t s => exact (iff_of_eq (congrArg₂ _ (ht t w) (ht s w))).trans Subtype.val_inj
  | rel r ts =>
    obtain ⟨rfl⟩ := r
    exact (relMap_membershipSymbol M _).trans (iff_of_eq (congrArg₂ M.mem (ht _ w) (ht _ w)))
  | imp p q hp hq => exact imp_congr (hp w) (hq w)
  | @all k p hp =>
    have hs (x : D) : Fin.snoc (Subtype.val ∘ w) x.val = Subtype.val ∘ Fin.snoc w x := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    have hD (x : M) : (BoundedFormula.relabel (fun _ => Sum.inr (Fin.last k)) δ).Realize
        (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ w) x) ↔ x ∈ D := by
      rw [BoundedFormula.realize_relabel, hδ]
      refine iff_of_eq (congr (congrArg _ (funext fun _ => ?_)) (Subsingleton.elim _ _))
      simp
    refine ⟨fun h x => (hp _).mp (hs x ▸ h x.val ((hD _).mpr x.2)), fun h x hx => ?_⟩
    exact hs ⟨x, (hD x).mp hx⟩ ▸ (hp _).mpr (h _)

private theorem definable_iff_empty_formula {p : (α → M) → Prop} :
    M.Definable ∅ p ↔ ∃ φ : MembershipFormula α, ∀ v, p v ↔ M.Realize φ v := by
  let := M.str
  exact Set.empty_definable_iff.trans (exists_congr fun _ => Set.ext_iff)

include hM

private theorem chainUniverse_zermelo :
    (M.restrict (ChainUniverse M)).Models zermeloTheory := by
  let hz := hM.zermelo
  have he : InternalEmpty hz ∈ ChainUniverse M :=
    small_universe hM fun y hy => (mem_empty hz y hy).elim
  obtain ⟨δ, hδ⟩ := definable_iff_empty_formula.mp
    (def_chainUniverse (M := M) (A := ∅) (term_var ()))
  let p {n} (φ : MembershipFormula (Fin n ⊕ Unit)) (a : Fin n → ChainUniverse M) (z : M) : Prop :=
    ∃ h : z ∈ ChainUniverse M,
      (M.restrict (ChainUniverse M)).Realize φ (Sum.elim a fun _ => ⟨z, h⟩)
  have hd {n} (φ : MembershipFormula (Fin n ⊕ Unit)) (a : Fin n → ChainUniverse M) :
      M.Definable Set.univ fun v : Unit → M => p φ a (v ()) := by
    refine def_congr (def_and (def_chainUniverse (term_var ())) (definable_iff_formula.mpr
      ⟨n, Subtype.val ∘ a, relativize δ φ, fun _ => Iff.rfl⟩)) fun v => (exists_prop
        (a := v () ∈ ChainUniverse M)).symm.trans (exists_congr fun h => ?_)
    rw [← realize_relativize (fun x => hδ fun _ => x)]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    cases i <;> rfl
  let := (M.restrict (ChainUniverse M)).str
  refine ⟨⟨⟨_, he⟩⟩, (model_zermeloTheory_iff (M.restrict (ChainUniverse M))).mpr
    ⟨(realize_extensionalitySentence _).mpr fun x y h => Subtype.ext (universe_ext hz h fun z hz =>
        universe_transitive hz y.2),
      (realize_emptySentence _).mpr ⟨⟨_, he⟩, fun z => mem_empty hz z.val⟩,
      (realize_pairingSentence _).mpr fun x y => ⟨⟨_, universe_pair hM x.2 y.2⟩, fun z =>
        (mem_pair hz).trans (or_congr Subtype.ext_iff Subtype.ext_iff).symm⟩,
      (realize_unionSentence _).mpr fun x => ⟨⟨_, universe_union hz x.2⟩, fun z =>
        (mem_union hz).trans ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, universe_transitive ha x.2⟩, ha, h⟩,
          fun ⟨a, ha, h⟩ => ⟨a.val, ha, h⟩⟩⟩,
      (realize_powersetSentence _).mpr fun x => ⟨⟨_, universe_power hz x.2⟩, fun z =>
        (mem_power hz).trans ⟨fun h a => h a.val,
          fun h a ha => h ⟨a, universe_transitive ha z.2⟩ ha⟩⟩,
      (realize_infinitySentence _).mpr ?_,
      fun n φ => (realize_separationSentence _ n φ).mpr fun a x => ?_,
      fun n φ => (realize_inductionSentence _ n φ).mpr fun a h x => ?_⟩⟩
  · obtain ⟨w, hwU, ⟨e, he, hew⟩, hw⟩ := universe_inductive hM
    refine ⟨⟨w, hwU⟩, ⟨⟨e, universe_transitive hew hwU⟩, fun z => he z.val, hew⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, hyw⟩ := hw x.val hx
    exact ⟨⟨y, universe_transitive hyw hwU⟩, fun z => (hy z.val).trans
      (or_congr Iff.rfl Subtype.ext_iff.symm), hyw⟩
  · obtain ⟨y, hy⟩ := zermelo_separate hz (hd φ a) x.val
    exact ⟨⟨y, universe_subset hz (fun z hz => ((hy z).mp hz).1) x.2⟩, fun z => (hy z.val).trans
      (and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.2, h⟩⟩)⟩
  · exact (zermelo_induction hz (p := fun z => z ∈ ChainUniverse M → p φ a z)
      (def_imp (def_chainUniverse (term_var ())) (hd φ a))
      (fun z ih hz => ⟨hz, h ⟨z, hz⟩ fun y hy => (ih y.val hy y.2).2⟩) x.val x.2).2

private theorem chain_universe : ∀ x, InternalChain M x → x ∈ ChainUniverse M := by
  have hd : M.Definable Set.univ fun v : Unit → M => InternalChain M (v ()) →
      v () ∈ ChainUniverse M := def_imp (by definability) (def_chainUniverse (term_var ()))
  refine zermelo_induction hM.zermelo hd fun x ih hx => ?_
  obtain rfl | ⟨y, hy, rfl⟩ := chain_cases hM.zermelo hx
  · exact small_universe hM fun y hy => (mem_empty _ y hy).elim
  · have h := ih y ((mem_singleton _).mpr rfl) hy
    exact universe_pair hM h h

private theorem restrict_chain {x : ChainUniverse M} (hx : InternalChain M x.val) :
    InternalChain (M.restrict (ChainUniverse M)) x := by
  obtain ⟨t, ht, hxt, hh⟩ := hx
  obtain ⟨s, hs, hxs⟩ := x.2
  refine ⟨⟨_, mem_of_subset hM.zermelo hs (tc_subset hM hs.1 hxs)⟩,
    fun y hy z hz => mem_tc_of_mem hM hy hz, self_mem_tc hM _, fun y hy u v hu hv =>
      Subtype.ext (hh y.val (tc_subset hM ht hxt _ hy) u.val v.val hu hv)⟩

private theorem chainUniverse_not_zf : ¬(M.restrict (ChainUniverse M)).Models zfTheory := by
  intro h
  obtain ⟨C, hC⟩ := exists_set_of_chains h
  obtain ⟨t, ⟨ht, c, hc, hct⟩, hCt⟩ := C.2
  exact hct (ht C.val hCt c (hC ⟨c, chain_universe hM c hc⟩ (restrict_chain hM hc)))

/-! ### Theories of a model with a definable copy in its inner model -/

omit hM

/-- The elements of `M` that satisfy `δ`. -/
private def DomainSet (δ : MembershipFormula Unit) (M : MembershipStructure.{u}) : Set M :=
  {x | M.Realize δ fun _ => x}

/-- The restriction of `M` to the elements that satisfy `δ`. -/
private abbrev DomainModel (δ : MembershipFormula Unit) (M : MembershipStructure.{u}) :
    MembershipStructure.{u} :=
  M.restrict (DomainSet δ M)

/-- `f` is an isomorphism from `M` to the elements that satisfy `ε` in the inner model of `M` given
by `δ`. In `M` the formula `R` defines the graph of `f`, and in the inner model `S` defines the
restriction of this graph to the inner model. -/
private structure IsCopy (M : MembershipStructure.{u}) (δ ε : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2)) (f : M → M) : Prop where
  injective : Function.Injective f
  mem_iff : ∀ x y, M.mem (f x) (f y) ↔ M.mem x y
  range : ∀ y, (∃ x, f x = y) ↔
    ∃ h : y ∈ DomainSet δ M, (⟨y, h⟩ : DomainSet δ M) ∈ DomainSet ε (DomainModel δ M)
  graph : ∀ x y, M.Realize R ![x, y] ↔ f x = y
  restrict : ∀ x y : DomainSet δ M, (DomainModel δ M).Realize S ![x, y] ↔ f x.val = y.val

variable {δ ε : MembershipFormula Unit} {R S : MembershipFormula (Fin 2)} {F : M → M}

/-- A bijection `f` that preserves and reflects membership, as an isomorphism of structures. -/
private def membershipEquiv {M : MembershipStructure.{u}} {N : MembershipStructure.{v}} (f : M ≃ N)
    (hf : ∀ x y, N.mem (f x) (f y) ↔ M.mem x y) : M ≃[setMembershipLanguage] N where
  toEquiv := f
  map_fun' r := Empty.elim r
  map_rel' r xs := by
    obtain ⟨rfl⟩ := r
    exact (relMap_membershipSymbol N (f ∘ xs)).trans
      ((hf (xs 0) (xs 1)).trans (relMap_membershipSymbol M xs).symm)

private theorem comp_pair {X Y : Type*} (g : X → Y) (x y : X) : g ∘ ![x, y] = ![g x, g y] :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

/-- If `IsCopy M δ ε R S F`, the map `F` as a bijection from `M` onto the inner model that `ε` gives
in the inner model of `M` given by `δ`. -/
private noncomputable def IsCopy.equiv (h : IsCopy M δ ε R S F) :
    M ≃ DomainModel ε (DomainModel δ M) :=
  .ofBijective (fun x =>
      ⟨⟨F x, ((h.range _).mp ⟨x, rfl⟩).choose⟩, ((h.range _).mp ⟨x, rfl⟩).choose_spec⟩)
    ⟨fun _ _ he => h.injective (congrArg (fun z => z.val.val) he), fun y =>
      ((h.range y.val.val).mpr ⟨y.val.2, y.2⟩).imp fun _ hx => Subtype.ext (Subtype.ext hx)⟩

private theorem IsCopy.realize (h : IsCopy M δ ε R S F) {α : Type} (φ : MembershipFormula α)
    (v : α → M) : (DomainModel ε (DomainModel δ M)).Realize φ (h.equiv ∘ v) ↔ M.Realize φ v := by
  let := M.str
  let := (DomainModel ε (DomainModel δ M)).str
  exact StrongHomClass.realize_formula (membershipEquiv h.equiv h.mem_iff) φ

private theorem IsCopy.child (h : IsCopy M δ ε R S F) :
    IsCopy (DomainModel δ M) ε δ S R fun x => (h.equiv x.val).val where
  injective _ _ he := Subtype.ext (h.injective (congrArg Subtype.val he))
  mem_iff x y := h.mem_iff x.val y.val
  range y := by
    have hq x : h.equiv x ∈ DomainSet δ _ ↔ x ∈ DomainSet δ M := h.realize δ fun _ => x
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(h.equiv x.val).2, (hq x.val).mpr x.2⟩
    · rintro ⟨hy, hyδ⟩
      obtain ⟨x, hx⟩ := h.equiv.surjective ⟨y, hy⟩
      exact ⟨⟨x, (hq x).mp (hx ▸ hyδ)⟩, congrArg Subtype.val hx⟩
  graph x y := (h.restrict x y).trans ⟨fun he => Subtype.ext he, congrArg Subtype.val⟩
  restrict x y := by
    obtain ⟨a, rfl⟩ := h.equiv.surjective x
    obtain ⟨b, rfl⟩ := h.equiv.surjective y
    rw [← comp_pair, h.realize, h.graph]
    exact h.injective.eq_iff.symm.trans ⟨fun he => Subtype.ext he, congrArg Subtype.val⟩

/-- The sentence that holds in `M` exactly when some `f` satisfies `IsCopy M δ ε R S f`. -/
private def copySentence (δ ε : MembershipFormula Unit) (R S : MembershipFormula (Fin 2)) :
    MembershipSentence :=
  (instantiateFormula R (![0, 1] : Fin 2 → Fin 2)).ex.all ⊓
  ((instantiateFormula (δ ⊓ relativize δ ε) fun _ => (0 : Fin 1)).imp
    (instantiateFormula R (![1, 0] : Fin 2 → Fin 2)).ex).all ⊓
  ((instantiateFormula R (![0, 2] : Fin 2 → Fin 4)).imp
    ((instantiateFormula R (![1, 3] : Fin 2 → Fin 4)).imp
      ((eqFormula (n := 4) 0 1).iff (eqFormula 2 3) ⊓
        (memFormula (n := 4) 0 1).iff (memFormula 2 3)))).alls ⊓
  ((instantiateFormula R (![0, 1] : Fin 2 → Fin 2)).imp
    (instantiateFormula (δ ⊓ relativize δ ε) fun _ => (1 : Fin 2))).alls ⊓
  ((instantiateFormula δ fun _ => (0 : Fin 2)).imp ((instantiateFormula δ fun _ => (1 : Fin 2)).imp
    ((instantiateFormula (relativize δ S) (![0, 1] : Fin 2 → Fin 2)).iff
      (instantiateFormula R (![0, 1] : Fin 2 → Fin 2))))).alls

private theorem realize_copySentence :
    @Sentence.Realize _ M M.str (copySentence δ ε R S) ↔ ∃ f, IsCopy M δ ε R S f := by
  let := M.str
  have hall {n : ℕ} (p : MembershipBoundedFormula n) :
      BoundedFormula.Realize p.alls Empty.elim (Fin.elim0 : Fin 0 → M) ↔
        ∀ v : Fin n → M, p.Realize Empty.elim v := by
    rw [← (show (default : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _)]
    exact BoundedFormula.realize_alls
  have hδ {n : ℕ} (v : Fin n → M) i : Formula.Realize δ (v ∘ fun _ => i) ↔ v i ∈ DomainSet δ M :=
    Iff.rfl
  have hν {n : ℕ} (v : Fin n → M) i : Formula.Realize (δ ⊓ relativize δ ε) (v ∘ fun _ => i) ↔
      ∃ h : v i ∈ DomainSet δ M, (⟨v i, h⟩ : DomainSet δ M) ∈ DomainSet ε (DomainModel δ M) :=
    Formula.realize_inf.trans ((exists_prop (a := v i ∈ DomainSet δ M)).symm.trans
      (exists_congr fun h => realize_relativize (fun _ => Iff.rfl) ε fun _ => ⟨v i, h⟩))
  have hS (x y : DomainSet δ M) : Formula.Realize (relativize δ S) ![x.val, y.val] ↔ _ :=
    comp_pair Subtype.val x y ▸ realize_relativize (fun _ => Iff.rfl) S ![x, y]
  rw [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0, copySentence]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, hall,
    realize_instantiateFormula, BoundedFormula.realize_iff, realize_eqFormula, realize_memFormula,
    comp_pair, hδ, hν]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    choose f hf using h1
    have hR x y : M.Realize R ![x, y] ↔ f x = y :=
      ⟨fun h => (h3 ![x, x, f x, y] (hf x) h).1.mp rfl, fun h => h ▸ hf x⟩
    exact ⟨f, fun x y => (h3 ![x, y, f x, f y] (hf x) (hf y)).1.mpr,
      fun x y => (h3 ![x, y, f x, f y] (hf x) (hf y)).2.symm,
      fun y => ⟨fun ⟨x, hx⟩ => h4 ![x, y] ((hR x y).mpr hx), fun hy => (h2 y hy).imp fun x =>
        (hR x y).mp⟩, hR, fun x y => (hS x y).symm.trans ((h5 ![x, y] x.2 y.2).trans (hR _ _))⟩
  · rintro ⟨f, h⟩
    refine ⟨⟨⟨⟨fun x => ⟨f x, (h.graph _ _).mpr rfl⟩, fun y hy => ((h.range y).mpr hy).imp
      fun x => (h.graph x y).mpr⟩, fun v h1 h2 => ?_⟩, fun v h1 =>
        (h.range _).mp ⟨_, (h.graph _ _).mp h1⟩⟩, fun v hx hy => (hS ⟨v 0, hx⟩ ⟨v 1, hy⟩).trans
          ((h.restrict _ _).trans (h.graph _ _).symm)⟩
    rw [← (h.graph _ _).mp h1, ← (h.graph _ _).mp h2]
    exact ⟨h.injective.eq_iff.symm, (h.mem_iff _ _).symm⟩

/-- The theory whose nonempty models are the nonempty models `M` of `T` whose inner model given by
`δ` is a nonempty model of `U`, and for which some `f` satisfies `IsCopy M δ ε R S f`. -/
private def pairTheory (T U : MembershipTheory) (δ ε : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2)) : MembershipTheory :=
  T ∪ (fun σ => relativize δ σ) '' U ∪ {copySentence δ ε R S}

private theorem models_pairTheory {T U : MembershipTheory} : M.Models (pairTheory T U δ ε R S) ↔
    M.Models T ∧ (DomainModel δ M).Models U ∧ ∃ f, IsCopy M δ ε R S f := by
  let := M.str
  have hU : M ⊨ ((fun σ => relativize δ σ) '' U : MembershipTheory) ↔
      @Theory.Model _ (DomainSet δ M) (DomainModel δ M).str U := by
    rw [Theory.model_iff, Set.forall_mem_image, @Theory.model_iff _ _ (DomainModel δ M).str]
    refine forall₂_congr fun σ _ => ?_
    have h := realize_relativize (D := DomainSet δ M) (fun _ => Iff.rfl) σ default
    rwa [Subsingleton.elim (Subtype.val ∘ default) default] at h
  rw [MembershipStructure.Models, pairTheory, Theory.model_union_iff, Theory.model_union_iff, hU,
    Theory.model_singleton_iff, realize_copySentence]
  exact ⟨fun ⟨⟨x⟩, ⟨hT, hU⟩, f, hf⟩ => ⟨⟨⟨x⟩, hT⟩,
      ⟨⟨⟨f x, ((hf.range _).mp ⟨x, rfl⟩).choose⟩⟩, hU⟩, f, hf⟩,
    fun ⟨⟨hM, hT⟩, ⟨_, hU⟩, hf⟩ => ⟨hM, ⟨hT, hU⟩, hf⟩⟩

/-- The scheme with tuples of length one whose domain is defined by `δ`, and whose equality and
membership are those of the elements that satisfy `δ`. -/
private abbrev domainScheme (δ : MembershipFormula Unit) : InterpretationScheme where
  arity := 1
  domain := δ.relabel fun _ => 0
  equality := δ.relabel (fun _ => (0, 0)) ⊓ δ.relabel (fun _ => (1, 0)) ⊓
    (Term.var (0, 0)).equal (Term.var (1, 0))
  membership := δ.relabel (fun _ => (0, 0)) ⊓ δ.relabel (fun _ => (1, 0)) ⊓
    membershipSymbol.formula₂ (.var (0, 0)) (.var (1, 0))

/-- The formula `R` as a relation between the value and the representative of a round trip through
two codings with tuples of length one. -/
private def roundTripFormula (R : MembershipFormula (Fin 2)) :
    MembershipFormula (Unit ⊕ (Fin 1 × Fin 1)) :=
  R.relabel ![.inl (), .inr (0, 0)]

/-- The coding of `N` in `M` with tuples of length one by a bijection `f` from `N` to the inner
model of `M` given by `δ`: the representative of `x` is `f x`. -/
private abbrev domainCoding {N : MembershipStructure.{u}} (f : N ≃ DomainModel δ M) :
    ModelCoding M N where
  arity := 1
  domain v := v 0 ∈ DomainSet δ M
  decode v := f.symm ⟨v.val 0, v.property⟩

private theorem domainCoding_surjective {N : MembershipStructure.{u}} (f : N ≃ DomainModel δ M) :
    Function.Surjective (domainCoding f).decode := fun x =>
  ⟨⟨fun _ => (f x).val, (f x).property⟩, f.symm_apply_apply x⟩

private theorem domainScheme_realizes {N : MembershipStructure.{u}} (f : N ≃ DomainModel δ M)
    (hf : ∀ x y, (DomainModel δ M).mem (f x) (f y) ↔ N.mem x y) :
    (domainScheme δ).Realizes (domainCoding f) := by
  let := M.str
  refine ⟨rfl, fun v => Formula.realize_relabel.symm, fun v => ?_, fun v => ?_⟩
  · change _ ↔ Formula.Realize (δ.relabel (fun _ => (0, 0)) ⊓ δ.relabel (fun _ => (1, 0)) ⊓
      (Term.var (0, 0)).equal (Term.var (1, 0))) v
    simp only [Formula.realize_inf, Formula.realize_relabel, Formula.realize_equal,
      Term.realize_var, and_assoc]
    exact ⟨fun ⟨hx, hy, he⟩ => ⟨hx, hy, congrArg Subtype.val (f.symm.injective he)⟩,
      fun ⟨hx, hy, he⟩ => ⟨hx, hy, congrArg f.symm (Subtype.ext he)⟩⟩
  · change _ ↔ Formula.Realize (δ.relabel (fun _ => (0, 0)) ⊓ δ.relabel (fun _ => (1, 0)) ⊓
      membershipSymbol.formula₂ (.var (0, 0)) (.var (1, 0))) v
    simp only [Formula.realize_inf, Formula.realize_relabel, Formula.realize_rel₂,
      Term.realize_var, and_assoc]
    have h (x y : DomainModel δ M) :
        N.mem (f.symm x) (f.symm y) ↔ (DomainModel δ M).mem x y := by
      rw [← hf, f.apply_symm_apply, f.apply_symm_apply]
    exact ⟨fun ⟨hx, hy, he⟩ => ⟨hx, hy, (h _ _).mp he⟩,
      fun ⟨hx, hy, he⟩ => ⟨hx, hy, (h ⟨_, hx⟩ ⟨_, hy⟩).mpr he⟩⟩

private theorem uniformRoundTrip {N : MembershipStructure.{u}} (f : N ≃ DomainModel δ M)
    (g : M ≃ DomainModel ε N) (h : ∀ v, (domainCoding f).RoundTrip (domainCoding g) v ↔
      M.Realize R ![v (.inl ()), v (.inr (0, 0))]) :
    UniformRoundTrip (domainScheme δ) (domainScheme ε) (roundTripFormula R) (domainCoding f)
      (domainCoding g) := by
  let := M.str
  refine ⟨rfl, rfl, fun v => (h v).trans ?_⟩
  rw [roundTripFormula, Formula.realize_relabel]
  exact iff_of_eq (congrArg R.Realize (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))

private theorem IsCopy.uniformWitness (h : IsCopy M δ ε R S F) :
    ∃ (I : ModelCoding M (DomainModel δ M)) (J : ModelCoding (DomainModel δ M) M),
      Function.Surjective I.decode ∧ Function.Surjective J.decode ∧
        (domainScheme δ).Realizes I ∧ (domainScheme ε).Realizes J ∧
        UniformRoundTrip (domainScheme δ) (domainScheme ε) (roundTripFormula R) I J ∧
        UniformRoundTrip (domainScheme ε) (domainScheme δ) (roundTripFormula S) J I := by
  refine ⟨domainCoding (_root_.Equiv.refl _), domainCoding h.equiv, domainCoding_surjective _,
    domainCoding_surjective _, domainScheme_realizes _ fun _ _ => Iff.rfl,
    domainScheme_realizes _ h.mem_iff, uniformRoundTrip _ _ fun v => ?_,
    uniformRoundTrip _ _ fun v => ?_⟩
  · rw [h.graph]
    refine ⟨fun ⟨hv, hv', he⟩ => (congrArg F he.symm).trans
      (congrArg (fun z => z.val.val) (h.equiv.apply_symm_apply _)), fun he => ?_⟩
    have hv : ∀ j : Fin 1, v (.inr (j, 0)) ∈ DomainSet δ M := fun j =>
      Subsingleton.elim 0 j ▸ Set.mem_of_eq_of_mem he.symm (h.equiv (v (.inl ()))).val.2
    have he1 : (⟨v (.inr (0, 0)), hv 0⟩ : DomainSet δ M) = (h.equiv (v (.inl ()))).val :=
      Subtype.ext he.symm
    exact ⟨hv, Set.mem_of_eq_of_mem he1 (h.equiv _).2, h.equiv.symm_apply_eq.mpr (Subtype.ext he1)⟩
  · rw [h.restrict]
    refine ⟨fun ⟨hv, hv', he⟩ => (congrArg (fun x => F x.val) he.symm).trans
      (congrArg (fun z => z.val.val) (h.equiv.apply_symm_apply _)), fun he => ?_⟩
    have he0 : v (.inr (0, 0)) = (h.equiv (v (.inl ())).val).val := Subtype.ext he.symm
    have hv : ∀ j : Fin 1, v (.inr (j, 0)) ∈ DomainSet ε (DomainModel δ M) := fun j =>
      Subsingleton.elim 0 j ▸ Set.mem_of_eq_of_mem he0 (h.equiv _).2
    have hi : (domainCoding h.equiv).decode ⟨fun i => v (.inr (0, i)), hv 0⟩ = (v (.inl ())).val :=
      h.equiv.symm_apply_eq.mpr (Subtype.ext he0)
    exact ⟨hv, Set.mem_of_eq_of_mem hi (v (.inl ())).2, Subtype.ext hi⟩

private theorem pairTheory_child {T U : MembershipTheory} (h : M.Models (pairTheory T U δ ε R S)) :
    (DomainModel δ M).Models (pairTheory U T ε δ S R) := by
  obtain ⟨⟨hM, hT⟩, hU, f, hf⟩ := models_pairTheory.mp h
  let := M.str
  let := (DomainModel ε (DomainModel δ M)).str
  exact models_pairTheory.mpr ⟨hU, ⟨hM.map hf.equiv, StrongHomClass.theory_model
    (membershipEquiv hf.equiv hf.mem_iff)⟩, _, hf.child⟩

private theorem pairTheory_biInterpretable (T U : MembershipTheory)
    (δ ε : MembershipFormula Unit) (R S : MembershipFormula (Fin 2)) :
    BiInterpretableTheories.{u} (pairTheory T U δ ε R S) (pairTheory U T ε δ S R) := by
  refine ⟨domainScheme δ, domainScheme ε, roundTripFormula R, roundTripFormula S, fun M hM => ?_,
    fun N hN => ?_⟩
  · obtain ⟨_, _, _, hf⟩ := models_pairTheory.mp hM
    obtain ⟨I, J, h⟩ := hf.uniformWitness
    exact ⟨DomainModel δ M, I, J, pairTheory_child hM, h⟩
  · obtain ⟨_, _, _, hf⟩ := models_pairTheory.mp hN
    obtain ⟨J, I, hJ, hI, hTj, hSi, hS, hR⟩ := hf.uniformWitness
    exact ⟨DomainModel ε N, I, J, pairTheory_child hN, hI, hJ, hSi, hTj, hR, hS⟩

include hM

private theorem exists_isCopy : ∃ (δ ε : MembershipFormula Unit) (R S : MembershipFormula (Fin 2)),
    DomainSet δ M = ChainUniverse M ∧ IsCopy M δ ε R S (InternalCode hM) := by
  have hN := chainUniverse_zermelo hM
  obtain ⟨δ, hδ⟩ := definable_iff_empty_formula.mp
    (def_chainUniverse (M := M) (A := ∅) (term_var ()))
  have ht : (M.restrict (ChainUniverse M)).Definable ∅ fun v : Unit → ChainUniverse M =>
      InternalTower (M.restrict (ChainUniverse M)) (v ()) := by definability
  obtain ⟨ε, hε⟩ := definable_iff_empty_formula.mp (def_congr ht fun v => restrict_tower hM (v ()))
  obtain ⟨R, hR⟩ := definable_iff_empty_formula.mp (def_congr (A := ∅)
    (def_value hM.zermelo (codeStep_definable _)) fun v => (code_eq_iff hM).symm)
  obtain ⟨S, hS⟩ := definable_iff_empty_formula.mp (def_congr (A := ∅)
    (def_value hN (codeStep_definable _)) fun v => restrict_value hM hN (v 0) (v 1))
  have hδ' : DomainSet δ M = ChainUniverse M := Set.ext fun x => (hδ fun _ => x).symm
  have h : ∃ (ε : MembershipFormula Unit) (S : MembershipFormula (Fin 2)),
      (∀ x : ChainUniverse M, (∃ y, InternalCode hM y = x.val) ↔
        x ∈ DomainSet ε (M.restrict (ChainUniverse M))) ∧ ∀ x y : ChainUniverse M,
          InternalCode hM x.val = y.val ↔ (M.restrict (ChainUniverse M)).Realize S ![x, y] :=
    ⟨ε, S, fun x => hε fun _ => x, fun x y => hS ![x, y]⟩
  rw [← hδ'] at h
  obtain ⟨ε, S, hε, hS⟩ := h
  exact ⟨δ, ε, R, S, hδ', code_injective hM, fun _ _ => code_mem_code hM,
    fun y => ⟨fun ⟨x, hx⟩ => have hy : y ∈ DomainSet δ M := hδ' ▸ hx ▸ code_mem_universe hM x
      ⟨hy, (hε ⟨y, hy⟩).mp ⟨x, hx⟩⟩, fun ⟨hy, h⟩ => (hε ⟨y, hy⟩).mpr h⟩,
    fun x y => (hR ![x, y]).symm, fun x y => (hS x y).symm⟩

private theorem chainUniverse_biInterpretable :
    M.BiInterpretable (M.restrict (ChainUniverse M)) := by
  obtain ⟨δ, ε, R, S, hδ, h⟩ := exists_isCopy hM
  obtain ⟨I, J, hI, hJ, hSI, hTJ, hIJ, hJI⟩ := h.uniformWitness
  exact hδ ▸ biInterpretable_of_uniformWitness _ _ _ _ I J hI hJ hSI hTJ hIJ hJI

omit hM

private theorem exists_wellFounded_zf_model :
    ∃ M : MembershipStructure.{u}, M.Models zfTheory ∧ WellFounded M.mem := by
  let V := zfSetMembershipStructure.{u}
  let := V.str
  have : Countable setMembershipLanguage.Symbols := by
    unfold FirstOrder.Language.Symbols setMembershipLanguage
    infer_instance
  have hc : setMembershipLanguage.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have : Infinite ZFSet.{u} :=
    Infinite.of_injective (fun n : ℕ => Ordinal.toZFSet (n : Ordinal.{u}))
      (fun _ _ h => Nat.cast_injective (Ordinal.toZFSet_injective h))
  obtain ⟨N, ⟨j⟩, hcard⟩ := FirstOrder.Language.exists_elementaryEmbedding_card_eq_of_le
    setMembershipLanguage ZFSet.{u} Cardinal.aleph0 le_rfl
    (by simpa using hc) (by simp)
  have hN : Infinite N := Cardinal.aleph0_le_mk_iff.mp hcard.ge
  exact ⟨N, ⟨hN.nonempty, (j.elementarilyEquivalent.theory_model_iff).mpr universe_zf.2⟩,
    ZFSet.mem_wf.onFun.mono fun x y h => (j.map_rel membershipSymbol ![x, y]).mpr h⟩

end InnerModel

@[expose] public section

/-- The interpretation of a definable subclass by the one-coordinate inclusion coding. -/
theorem inclusionCoding_isInterpretation (M : MembershipStructure.{u}) (D : Set M)
    (hD : Set.univ.Definable setMembershipLanguage {v : Fin 1 → M | v 0 ∈ D}) :
    (inclusionCoding M D).IsInterpretation := by
  have hd {α : Type} (i : α) : M.Definable Set.univ fun v => v i ∈ D :=
    def_reindex (p := fun v : Fin 1 → M => v 0 ∈ D) hD fun _ => i
  refine ⟨fun x => ⟨⟨fun _ => x.val, x.property⟩, rfl⟩, hd 0,
    def_congr (def_and (hd (0, 0)) (def_and (hd (1, 0))
      (term_eq (term_var (0, 0)) (term_var (1, 0))))) fun v => ?_,
    def_congr (def_and (hd (0, 0)) (def_and (hd (1, 0))
      (term_mem (term_var (0, 0)) (term_var (1, 0))))) fun v => ?_⟩
  · exact ⟨fun ⟨h0, h1, he⟩ => ⟨h0, h1, Subtype.ext he⟩,
      fun ⟨h0, h1, he⟩ => ⟨h0, h1, congrArg Subtype.val he⟩⟩
  · exact ⟨fun ⟨h0, h1, he⟩ => ⟨h0, h1, he⟩, fun ⟨h0, h1, he⟩ => ⟨h0, h1, he⟩⟩

/-- Mathlib's universe of sets satisfies the membership theory of Zermelo–Fraenkel set theory. -/
theorem zfSet_model_zfTheory :
    @Theory.Model setMembershipLanguage ZFSet.{u} zfSetMembershipStructure.str zfTheory :=
  universe_zf.2

/-- Every model of ZF has a definable inner model of Zermelo set theory containing all its
internal ordinals. This inner model fails replacement, is bi-interpretable with its ambient
model, and the inclusion coding is an interpretation. The ambient membership relation can be
externally ill-founded. -/
theorem exists_biInterpretable_innerModel (M : MembershipStructure.{u})
    (hM : M ⊨ zfTheory) :
    ∃ D : Set M,
      Set.univ.Definable setMembershipLanguage {v : Fin 1 → M | v 0 ∈ D} ∧
      (inclusionCoding M D).IsInterpretation ∧ M.IsTransitiveClass D ∧
      (∀ x, M.IsInternalOrdinal x → x ∈ D) ∧
      @Theory.Model _ D (M.restrict D).str zermeloTheory ∧
      ¬@Theory.Model _ D (M.restrict D).str replacementTheory ∧
      M.BiInterpretable (M.restrict D) := by
  have hEmpty : M ⊨ emptySentence :=
    hM.realize_of_mem emptySentence (Set.subset_union_left emptySentence_mem_zermeloTheory)
  obtain ⟨x, _⟩ := (realize_emptySentence M).mp hEmpty
  have h : M.Models zfTheory := ⟨⟨x⟩, hM⟩
  have hD := def_chainUniverse (M := M) (A := Set.univ) (term_var (0 : Fin 1))
  have hZ := chainUniverse_zermelo h
  exact ⟨ChainUniverse M, hD, inclusionCoding_isInterpretation M _ hD,
    fun _ _ => universe_transitive, fun _ => universe_ordinals h.zermelo, hZ.2,
    fun hR => chainUniverse_not_zf h ⟨hZ.1, @Theory.Model.union _ _ (_) _ _ hZ.2 hR⟩,
    chainUniverse_biInterpretable h⟩

/-- Two nonempty, externally well-founded models of Zermelo set theory can be
bi-interpretable while failing to be isomorphic. -/
theorem exists_wellFounded_biInterpretable_zermelo_models :
    ∃ (M N : MembershipStructure.{u}), Nonempty M ∧ Nonempty N ∧
      M ⊨ zermeloTheory ∧ N ⊨ zermeloTheory ∧
      WellFounded M.mem ∧ WellFounded N.mem ∧ M.BiInterpretable N ∧
      ¬Nonempty (M ≃[setMembershipLanguage] N) := by
  obtain ⟨M, hM, hwf⟩ := exists_wellFounded_zf_model.{u}
  have hN := chainUniverse_zermelo hM
  let := (M.restrict (ChainUniverse M)).str
  exact ⟨M, M.restrict (ChainUniverse M), hM.1, hN.1, hM.zermelo.2, hN.2, hwf, hwf.onFun,
    chainUniverse_biInterpretable hM, fun ⟨f⟩ => chainUniverse_not_zf hM
      ⟨hN.1, (StrongHomClass.elementarilyEquivalent f).theory_model_iff.mp hM.2⟩⟩

/-- Zermelo set theory fails semantic tightness and the two-model consequence of solidity. -/
theorem zermelo_not_semanticallyTight :
    ¬SemanticallyTight.{u} zermeloTheory ∧ ¬SemanticallySolid.{u} zermeloTheory := by
  obtain ⟨M, N, hnM, hnN, hM, hN, _, _, hbi, hne⟩ :=
    exists_wellFounded_biInterpretable_zermelo_models.{u}
  refine ⟨fun ht => hne (ht M N ⟨hnM, hM⟩ ⟨hnN, hN⟩ hbi), ?_⟩
  intro hs
  obtain ⟨I, J, hI, hJ, hround, _⟩ := hbi
  exact hne (hs M N I J ⟨hnM, hM⟩ ⟨hnN, hN⟩ hI hJ hround)

/-- Zermelo set theory fails tightness. It has two extensions with different classes of
nonempty models, bi-interpreted by a fixed pair of schemes and fixed composite formulas. -/
theorem zermelo_not_tight :
    ¬Tight.{u} zermeloTheory ∧
      ∃ T₁ T₂ : MembershipTheory, zermeloTheory ⊆ T₁ ∧ zermeloTheory ⊆ T₂ ∧
        LogicallyDistinct.{u} T₁ T₂ ∧ BiInterpretableTheories.{u} T₁ T₂ := by
  obtain ⟨M, hM, _⟩ := exists_wellFounded_zf_model.{u}
  obtain ⟨δ, ε, R, S, hδ, hc⟩ := exists_isCopy hM
  have hT : M.Models (pairTheory zfTheory zermeloTheory δ ε R S) :=
    models_pairTheory.mpr ⟨hM, by rw [DomainModel, hδ]; exact chainUniverse_zermelo hM, _, hc⟩
  have h₁ : zermeloTheory ⊆ pairTheory zfTheory zermeloTheory δ ε R S :=
    fun σ hσ => .inl (.inl (.inl hσ))
  have h₂ : zermeloTheory ⊆ pairTheory zermeloTheory zfTheory ε δ S R := fun σ hσ => .inl (.inl hσ)
  have hd : LogicallyDistinct.{u} (pairTheory zfTheory zermeloTheory δ ε R S)
      (pairTheory zermeloTheory zfTheory ε δ S R) := fun he => chainUniverse_not_zf hM
    (hδ ▸ (models_pairTheory.mp ((he _).mpr (pairTheory_child hT))).1)
  have hb := pairTheory_biInterpretable.{u} zfTheory zermeloTheory δ ε R S
  exact ⟨fun ht => ht _ _ h₁ h₂ hb hd, _, _, h₁, h₂, hd, hb⟩

end

end FirstOrder.Language.SetMembership
