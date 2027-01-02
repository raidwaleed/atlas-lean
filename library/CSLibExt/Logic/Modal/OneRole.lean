/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ALCFrameConsequence

/-!
# Coding finitely many ALC roles by one relation

Role `i : Fin m` uses the positive tag length `i.val + 1`. The embedding of a decoded
frame identifies its domain with the old points, so decoding need not preserve the
literal names of worlds. Individual names do not occur in ALC concepts.
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALC.OneRole

open HasDynamicDiamond HasDynamicBox

universe u d

variable {m : ℕ} {A : Type u} {W U : Type d}

local notation "Sig" => PFunctor.mkUnary

/-- There is a walk of exactly `j` steps from a given point, allowing repeated points. -/
def Walk (r : W → W → Prop) : ℕ → W → Prop
  | 0, _ => True
  | j + 1, x => ∃ y, r x y ∧ Walk r j y

/-- Height exactly `j`: a walk of length `j` exists but none of length `j + 1` does. -/
def Depth (r : W → W → Prop) (j : ℕ) (x : W) : Prop := Walk r j x ∧ ¬Walk r (j + 1) x

/-- An old point sees a dead end and starts a two-step walk. -/
def Old (r : W → W → Prop) (x : W) : Prop := (∃ y, r x y ∧ Depth r 0 y) ∧ Walk r 2 x

/-- The decoded relation uses a two-step walk whose midpoint sees a point of the
specified positive height. -/
def Edge (r : W → W → Prop) (i : Fin m) (x y : W) : Prop :=
  ∃ z, r x z ∧ (∃ t, r z t ∧ Depth r (i.val + 1) t) ∧ r z y

/-- The embedding `e` identifies `G` with the whole decoding of `F`: its image is exactly
the old points, and it preserves and reflects each decoded relation. -/
def Decoded (G : Frame W (Sig (Fin m))) (F : Frame U (Sig Unit)) (e : W ↪ U) : Prop :=
  Set.range e = {x | Old (F.diagonal ()) x} ∧
    ∀ i x y, G.diagonal i x y ↔ Edge (F.diagonal ()) i (e x) (e y)

private inductive Point (m : ℕ) (W : Type d) where
  | base (x : W)
  | link (i : Fin m) (y : W)
  | chain (n : ℕ)

private def step (G : Frame W (Sig (Fin m))) : Point m W → Point m W → Prop
  | .base x, .base y => x = y
  | .base _, .chain n => n = 0
  | .base x, .link i y => G.diagonal i x y
  | .link _ y, .base x => y = x
  | .link i _, .chain n => n = i.val + 1
  | .chain n, .chain k => n = k + 1
  | _, _ => False

private theorem realize (G : RoleFrame.{0, d} (Fin m)) :
    ∃ (F : RoleFrame.{0, d} Unit) (e : G.Domain ↪ F.Domain), Decoded G.frame F.frame e := by
  let r := step G.frame
  let e : G.Domain ↪ Point m G.Domain := ⟨Point.base, fun _ _ h => Point.base.inj h⟩
  let F : RoleFrame.{0, d} Unit :=
    ⟨Point m G.Domain, G.nonempty_domain.map e, Frame.ofRelations fun _ => r⟩
  have base (x) (j) : Walk r j (.base x) := by
    induction j with
    | zero => trivial
    | succ j ih => exact ⟨.base x, rfl, ih⟩
  have chain (j n) : Walk r j (.chain n) ↔ j ≤ n := by
    induction j generalizing n with
    | zero => exact iff_of_true trivial (Nat.zero_le _)
    | succ j ih =>
      constructor
      · rintro ⟨(_ | _ | k), hs, hw⟩
        · exact hs.elim
        · exact hs.elim
        · rw [show n = k + 1 from hs]
          exact Nat.succ_le_succ ((ih k).mp hw)
      · intro h
        cases n with
        | zero => exact (Nat.not_succ_le_zero _ h).elim
        | succ n => exact ⟨.chain n, rfl, (ih n).mpr (Nat.le_of_succ_le_succ h)⟩
  have depth (j) (p : Point m G.Domain) : Depth r j p ↔ p = .chain j := by
    cases p with
    | base x => simp [Depth, base]
    | link i y =>
      have hw : Walk r (j + 1) (.link i y) := ⟨.base y, rfl, base y j⟩
      simp [Depth, hw]
    | chain n => simp only [Depth, chain, Point.chain.injEq]; omega
  refine ⟨F, e, ?_, ?_⟩
  · change Set.range e = {x | Old r x}
    ext p
    simp only [Set.mem_range, Set.mem_ofPred_eq, Old, depth, exists_eq_right]
    cases p with
    | base x => exact iff_of_true ⟨x, rfl⟩ ⟨rfl, base x 2⟩
    | link i y => simp [e, r, step]
    | chain n => rw [chain]; simp [e, r, step]; omega
  · intro i x y
    change G.frame.diagonal i x y ↔ Edge r i (.base x) (.base y)
    simp only [Edge, depth, exists_eq_right]
    constructor
    · exact fun h => ⟨.link i y, h, rfl, rfl⟩
    · rintro ⟨(_ | ⟨j, z⟩ | _), hx, ht, hy⟩
      · exact (Nat.succ_ne_zero _ ht).elim
      · have hij : i = j := Fin.ext (Nat.succ.inj ht)
        have hzy : z = y := hy
        subst j z
        exact hx
      · exact hy.elim

/-- The name-free test for height `j`: `j + 1` boxes on bottom and `j` diamonds on top. -/
def delta (j : ℕ) : Concept A Unit :=
  ((dynBox () : Concept A Unit → _)^[j + 1] .false).and
    ((dynDiamond () : Concept A Unit → _)^[j] .true)

/-- The name-free test for membership in the decoded domain. -/
def omega : Concept A Unit :=
  (dynDiamond () (delta 0)).and (dynDiamond () (dynDiamond () .true))

/-- A midpoint for role `i` must see a point of height `i.val + 1`. -/
def tau (i : Fin m) : Concept A Unit := dynDiamond () (delta (i.val + 1))

/-- The three tests depend only on the role relation, not on the valuation of names. -/
theorem tests (I : Model U (Sig Unit) A) :
    (∀ j x, Satisfies I x (delta j) ↔ Depth (I.diagonal ()) j x) ∧
    (∀ x, Satisfies I x omega ↔ Old (I.diagonal ()) x) ∧
    ∀ (i : Fin m) x, Satisfies I x (tau i) ↔
      ∃ y, I.diagonal () x y ∧ Depth (I.diagonal ()) (i.val + 1) y := by
  have dia (j x) : Satisfies I x ((dynDiamond () : Concept A Unit → _)^[j] .true) ↔
      Walk (I.diagonal ()) j x := by
    induction j generalizing x with
    | zero => exact iff_of_true Satisfies.true trivial
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact Satisfies.dynDiamond_iff_exists.trans
        (exists_congr fun y => and_congr_right fun _ => ih y)
  have box (j x) : Satisfies I x ((dynBox () : Concept A Unit → _)^[j] .false) ↔
      ¬Walk (I.diagonal ()) j x := by
    induction j generalizing x with
    | zero => exact iff_of_false (fun h => h) (fun h => h trivial)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine Satisfies.dynBox_iff_forall.trans ?_
      simp only [Walk, not_exists, not_and]
      exact forall_congr' fun y => imp_congr_right fun _ => ih y
  have hd (j x) : Satisfies I x (delta j) ↔ Depth (I.diagonal ()) j x :=
    Satisfies.and_iff_and.trans (((box (j + 1) x).and (dia j x)).trans and_comm)
  refine ⟨hd, fun x => Satisfies.and_iff_and.trans ?_, fun i x =>
    Satisfies.dynDiamond_iff_exists.trans (exists_congr fun y => and_congr_right fun _ => hd _ y)⟩
  refine Iff.and ?_ (dia 2 x)
  exact Satisfies.dynDiamond_iff_exists.trans
    (exists_congr fun y => and_congr_right fun _ => hd 0 y)

/-- Keep atoms, bottom, negation and disjunction. Translate an existential restriction
by a two-step diamond guarded by the role tag and the old-point test. Universal
restriction is the dual in the underlying ALC syntax. -/
def translate : Concept A (Fin m) → Concept A Unit
  | .atom a => .atom a
  | .false => .false
  | .not C => .not (translate C)
  | .or C D => .or (translate C) (translate D)
  | .triangle i Cs => dynDiamond () ((tau i).and
      (dynDiamond () (omega.and (translate (Cs PUnit.unit)))))

/-- Truth under the one-role translation. Let the embedding `e` identify the domain of
`J` with the old points of `I` and the roles of `J` with their decoded relations. If
concept names agree along `e`, every concept holds at a source point exactly when its
translation holds at the corresponding old point. The models can be the modal parts of
any ALC interpretations. This holds for every positive number of roles and also for zero.
Derived here. -/
theorem decoded_truth (J : Model W (Sig (Fin m)) A) (I : Model U (Sig Unit) A)
    (e : W ↪ U) (h : Decoded J.toFrame I.toFrame e) (hv : ∀ x a, J.v x a ↔ I.v (e x) a)
    (C : Concept A (Fin m)) (x : W) :
    Satisfies J x C ↔ Satisfies I (e x) (translate C) := by
  induction C generalizing x with
  | atom a => exact hv x a
  | false => exact Iff.rfl
  | not C ih => exact not_congr (ih x)
  | or C D ih ik => exact (ih x).or (ik x)
  | triangle i Cs ih =>
    have ht : Proposition.triangle i Cs = dynDiamond i (Cs PUnit.unit) :=
      Proposition.unary_triangle_eq_dynDiamond Cs
    rw [translate, ht]
    obtain ⟨_, ho, htag⟩ := tests (m := m) I
    obtain ⟨old, cover⟩ := (Set.range_eq_iff _ _).mp h.1
    refine Satisfies.dynDiamond_iff_exists.trans (Iff.trans ?_ Satisfies.dynDiamond_iff_exists.symm)
    constructor
    · rintro ⟨y, hxy, hy⟩
      obtain ⟨z, hxz, hz, hzy⟩ := (h.2 i x y).mp hxy
      exact ⟨z, hxz, Satisfies.and_iff_and.mpr ⟨(htag i z).mpr hz,
        Satisfies.dynDiamond_iff_exists.mpr ⟨e y, hzy, Satisfies.and_iff_and.mpr
          ⟨(ho _).mpr (old y), (ih PUnit.unit y).mp hy⟩⟩⟩⟩
    · rintro ⟨z, hxz, hz⟩
      obtain ⟨htau, hd⟩ := Satisfies.and_iff_and.mp hz
      obtain ⟨t, hzt, ht⟩ := Satisfies.dynDiamond_iff_exists.mp hd
      obtain ⟨hot, hc⟩ := Satisfies.and_iff_and.mp ht
      obtain ⟨y, rfl⟩ := cover t ((ho t).mp hot)
      exact ⟨y, (h.2 i x y).mpr ⟨z, hxz, (htag i z).mp htau, hzt⟩, (ih PUnit.unit y).mpr hc⟩

/-- The translated universal restriction tests every tagged successor and then every
old successor of that midpoint. Both tests are vacuous if there is no such successor. -/
theorem translate_box (I : Model U (Sig Unit) A) (x : U) (i : Fin m) (C : Concept A (Fin m)) :
    Satisfies I x (translate (dynBox i C)) ↔ Satisfies I x
      (dynBox () ((tau i).not.or (dynBox () (omega.not.or (translate C))))) := by
  change (¬Satisfies I x (dynDiamond () ((tau i).and
    (dynDiamond () (omega.and (translate C).not))))) ↔ _
  refine (not_congr Satisfies.dynDiamond_iff_exists).trans
    (Iff.trans ?_ Satisfies.dynBox_iff_forall.symm)
  rw [not_exists]
  refine forall_congr' fun z => not_and.trans (imp_congr_right fun _ => ?_)
  refine (not_congr Satisfies.and_iff_and).trans
    (not_and_or.trans (Iff.trans ?_ Satisfies.or_iff_or.symm))
  refine Iff.or Iff.rfl ((not_congr Satisfies.dynDiamond_iff_exists).trans
    (Iff.trans ?_ Satisfies.dynBox_iff_forall.symm))
  rw [not_exists]
  refine forall_congr' fun y => not_and.trans (imp_congr_right fun _ => ?_)
  refine (not_congr Satisfies.and_iff_and).trans
    (not_and_or.trans (Iff.trans ?_ Satisfies.or_iff_or.symm))
  exact Iff.or Iff.rfl not_not

/-- Guard the translation by the old-point test, making it true outside the decoded domain. -/
def sharp (C : Concept A (Fin m)) : Concept A Unit := omega.not.or (translate C)

private theorem valid_sharp {G : Frame W (Sig (Fin m))} {F : Frame U (Sig Unit)} {e : W ↪ U}
    (h : Decoded G F e) (C : Concept A (Fin m)) : FrameValid G C ↔ FrameValid F (sharp C) := by
  rw [frameValid_iff, frameValid_iff]
  obtain ⟨old, cover⟩ := (Set.range_eq_iff _ _).mp h.1
  constructor
  · rintro valid ⟨F', v⟩ (heq : F' = F) z
    subst F'
    let I : Model U (Sig Unit) A := ⟨F, v⟩
    by_cases hz : Satisfies I z omega
    · obtain ⟨x, rfl⟩ := cover z (((tests (m := m) I).2.1 z).mp hz)
      let J : Model W (Sig (Fin m)) A := ⟨G, v ∘ e⟩
      exact Or.inr ((decoded_truth J I e h (fun _ _ => Iff.rfl) C x).mp (valid J rfl x))
    · exact Or.inl hz
  · rintro valid ⟨G', v⟩ (heq : G' = G) x
    subst G'
    let I : Model U (Sig Unit) A := ⟨F, Function.extend e v (fun _ _ => False)⟩
    have hv (y : W) (a : A) : v y a ↔ I.v (e y) a := by
      simp only [I, e.injective.extend_apply]
    apply (decoded_truth ⟨G, v⟩ I e h hv C x).mpr
    exact (Satisfies.or_iff_or.mp (valid I rfl (e x))).resolve_left
      fun hn => hn (((tests (m := m) I).2.1 _).mpr (old x))

/-- **Realizing a finite role signature inside one relation.** Every nonempty frame on
`m` roles is the whole decoding of a one-role frame up to the indicated embedding. For
any finite list of premises, frame consequence is equivalent to frame consequence of the
guarded translations. The empty conjunction is top. Premise and conclusion validities
quantify independently over all valuations. The statements hold for `m ≥ 1` and also
for the empty signature. The realization and equivalence are derived here.

Source: [P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in
Description Logic* (§5, Theorem 20, p. 746)][bonatti2009circumscription] (not read; unverified),
for the use of one-role frame consequence, attributed there to Thomason. -/
theorem realization_and_consequence (Cs : List (Concept A (Fin m))) (D : Concept A (Fin m)) :
    (∀ G : RoleFrame.{0, d} (Fin m),
      ∃ (F : RoleFrame.{0, d} Unit) (e : G.Domain ↪ F.Domain), Decoded G.frame F.frame e) ∧
    (FrameConsequence.{u, 0, d} (finiteAnd Cs) D ↔
      FrameConsequence.{u, 0, d} (finiteAnd (Cs.map sharp)) (sharp D)) := by
  have conj {R : Type} {V : Type d} (G : Frame V (Sig R)) (L : List (Concept A R)) :
      FrameValid G (finiteAnd L) ↔ ∀ C ∈ L, FrameValid G C := by
    simp only [frameValid_iff]
    constructor
    · exact fun h C hc I he x => Satisfies.finiteAnd_iff_forall.mp (h I he x) C hc
    · exact fun h I he x => Satisfies.finiteAnd_iff_forall.mpr fun C hc => h C hc I he x
  refine ⟨realize, ?_⟩
  rw [frameConsequence_iff, frameConsequence_iff]
  constructor
  · intro h F hp
    let P := Old (F.frame.diagonal ())
    by_cases hP : Nonempty (Subtype P)
    · let G : RoleFrame.{0, d} (Fin m) :=
        ⟨Subtype P, hP, Frame.ofRelations fun i x y => Edge (F.frame.diagonal ()) i x.val y.val⟩
      have hd : Decoded G.frame F.frame (Function.Embedding.subtype P) :=
        ⟨Subtype.range_coe (s := {x | P x}), fun _ _ _ => Iff.rfl⟩
      apply (valid_sharp hd D).mp
      apply h G
      rw [conj] at hp ⊢
      exact fun C hc => (valid_sharp hd C).mpr (hp _ (List.mem_map_of_mem hc))
    · rw [frameValid_iff]
      intro I he x
      left
      intro hx
      have ho := ((tests (m := m) I).2.1 x).mp hx
      rw [he] at ho
      exact hP ⟨x, ho⟩
  · intro h G hp
    obtain ⟨F, e, hd⟩ := realize G
    apply (valid_sharp hd D).mpr
    apply h F
    rw [conj] at hp ⊢
    rw [List.forall_mem_map]
    exact fun C hc => (valid_sharp hd C).mp (hp C hc)

end Cslib.Logic.Modal.ALC.OneRole
