/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TableauChase

/-!
# The chase test for join dependencies and lossless joins

On top of `CSLibExt/Databases/TableauChase.lean`, this module proves the chase test for
implication of a join dependency and the lossless-join tableau test for any finite number of
schemes.

* `jdTableau`: the tableau query of a join dependency built from supplied labels, the usual
  fresh tableau when the labelling is injective.
* `impliesJD_of_summary_mem`: if a reachable tableau query contains its summary among its
  rows, the chased dependencies imply the join dependency.
* `impliesJD_iff_summary_mem`: for terminal chase results, implication holds if and only if
  the summary is among the rows (Abiteboul–Hull–Vianu, Theorem 8.4.12(b)).
* `LosslessDecomposition` and the lossless-join test `losslessDecomposition_iff_summary_mem`,
  with `losslessDecomposition_iff_impliesJD` tying losslessness to implication of `⋈[l]` and
  `losslessDecomposition_pair_iff` tying the two-scheme case to `LosslessJoin`.

Uniqueness of terminal chase results is outside this module; no result here depends on it.

Abiteboul–Hull–Vianu's condition "tσ ∈ T" is stated as `q.summary ∈ q.rows` for every terminal
chase result `q`. Sufficiency holds for any reachable tableau query and any value type, while
necessity uses an embedding of the variables into the values.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 8.4. The Lean definitions and proofs are original.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.TableauChase

open TableauQuery

/-! ### The tableau query of a join dependency -/

/-- **Tableau query of a join dependency.** Let `j` be a join dependency over the finite input
attribute type `A` (`j.IsOver Finset.univ`: every attribute lies in some scheme), and let
`x : A → V` and `y : Fin j.schemes.length → A → V` be supplied labels. The tableau has, for each
position `i` of the scheme list of `j` with scheme `X`, the free tuple whose entry at `b` is
`x b` if `b ∈ X` and `y i b` otherwise; the summary is `x`, so the output index type is `A`. The
rows form the usual fresh tableau of `j`, with distinguished variables `x` and pairwise distinct
nondistinguished variables `y`, when the combined labelling `Sum.elim x (fun p => y p.1 p.2)` is
injective. The constructor does not require this, and the implication theorems below assume it
as `hxy`; without it the rows can collapse, and with `y i b = x b` every row is the summary. The
signature carries `[DecidableEq A]` and `[DecidableEq V]`. -/
def jdTableau {A V : Type*} [Fintype A] [DecidableEq A] [DecidableEq V] (j : JD A)
    (hj : j.IsOver Finset.univ) (x : A → V) (y : Fin j.schemes.length → A → V) :
    TableauQuery A V A where
  rows := Finset.univ.image fun i b => if b ∈ j.schemes[i] then x b else y i b
  summary := x
  summary_mem o := by
    obtain ⟨X, hX, hoX⟩ := Finset.mem_sup.mp
      ((List.foldr_sup_eq_sup_toFinset j.schemes).le (hj.ge (Finset.mem_univ o)))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hX)
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, hi⟩), o, ite_eq_left hoX⟩

/-- **Lossless decomposition into finitely many schemes.** For a finite attribute type `A` with
decidable equality, a type `D` of values with decidable equality, a finite set `F` of functional
dependencies and a list `l` of schemes, the decomposition of the schema `A` into `l` is lossless
for `F` with values in `D` when every finite relation `r` over `A` with values in `D` that
satisfies `F` on `A` (`SatisfiesOn F Finset.univ r`) is the natural join of its projections onto
the schemes of `l`. The definition does not require `l` to cover `A`;
`losslessDecomposition_iff_impliesJD` does. -/
def LosslessDecomposition (D : Type*) {A : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]
    (F : Finset (FD A)) (l : List (Finset A)) : Prop :=
  ∀ r : Finset (Tuple A D), IsOver Finset.univ r → SatisfiesOn F Finset.univ r →
    joinProjections l r = r

variable {A V D : Type*} [Fintype A] [DecidableEq A] [LinearOrder V] [DecidableEq D]
  {F : Finset (FD A)} {J : Finset (JD A)}

/-! ### The chase and implication of join dependencies -/

/-- Let `A` be a finite attribute type and `D` a value type, both with decidable equality.
If the schemes of a join dependency `j` cover `A`, then every finite relation over all of `A`
with values in `D` is contained in the join of its projections onto those schemes. -/
private theorem subset_joinProjections {r : Finset (Tuple A D)} (hr : IsOver Finset.univ r)
    {j : JD A} (hj : j.IsOver Finset.univ) : r ⊆ joinProjections j.schemes r := by
  intro t ht
  rw [mem_joinProjections hr j.schemes fun _ _ => Finset.subset_univ _,
    show schemaUnion j.schemes = Finset.univ from hj]
  exact ⟨hr t ht, fun _ _ => Finset.mem_image_of_mem _ ht⟩

omit [Fintype A] [LinearOrder V] [DecidableEq D] in
/-- For an attribute type `A` with decidable equality, a join dependency `j`, a scheme index
`i : Fin j.schemes.length`, labels `x : A → V` and `y : Fin j.schemes.length → A → V`, and a
valuation `ν : V → D`, the valuation of the row `fun b => if b ∈ j.schemes[i] then x b else y i b`
has the same restriction to `j.schemes[i]` as the valuation of `x`. -/
private theorem valuate_jdRow_restrict {j : JD A} (x : A → V) (y : Fin j.schemes.length → A → V)
    (ν : V → D) (i : Fin j.schemes.length) :
    (valuate ν fun b => if b ∈ j.schemes[i] then x b else y i b).restrict j.schemes[i] =
      (valuate ν x).restrict j.schemes[i] := by
  funext b
  by_cases hb : b ∈ j.schemes[i] <;> simp only [Tuple.restrict_apply, valuate, hb, ↓reduceIte]

/-- **The chase test is sufficient for implication.** Over a finite attribute type `A` with
decidable equality, linearly ordered variables and values `D` with decidable equality, let `F`
be a finite set of functional dependencies and `J` a finite set of join dependencies, let every
join dependency of `J` and the join dependency `j` be over `A` (`IsOver Finset.univ`), and let
the distinguished variables `x` and the nondistinguished variables `y` be pairwise distinct (the
map `Sum.elim x (fun p => y p.1 p.2)` is injective). If some tableau query `q` reached from
`jdTableau j hj x y` by finitely many chase steps for `F` and `J` has its summary among its
rows, then `F` and `J` imply `j` over `A` with values in `D`. -/
theorem impliesJD_of_summary_mem (hJ : ∀ j' ∈ J, j'.IsOver Finset.univ) {j : JD A}
    (hj : j.IsOver Finset.univ) {x : A → V} {y : Fin j.schemes.length → A → V}
    (hxy : Function.Injective (Sum.elim x fun p : Fin j.schemes.length × A => y p.1 p.2))
    {q : TableauQuery A V A}
    (hq : Relation.ReflTransGen (ChaseStep F J) (jdTableau j hj x y) q)
    (hmem : q.summary ∈ q.rows) : ImpliesJD D Finset.univ F J j := by
  refine ⟨hJ, hj, fun r hr hF hJr =>
    Finset.Subset.antisymm (fun t ht => ?_) (subset_joinProjections hr hj)⟩
  rw [mem_joinProjections hr j.schemes fun S _ => Finset.subset_univ _,
    show schemaUnion j.schemes = Finset.univ from hj] at ht
  obtain ⟨htU, hproj⟩ := ht
  choose s hsr hs using fun i : Fin j.schemes.length =>
    Finset.mem_image.mp (hproj j.schemes[i] (List.getElem_mem i.2))
  rcases isEmpty_or_nonempty D with hD | hD
  · -- All tuples are equal, so if `t ∉ r` then `r` is empty and the chase never adds a row.
    by_contra htr
    have hr₀ : ∀ s, s ∉ r := fun s hs =>
      htr ((Subsingleton.elim (α := A → Option D) s t) ▸ hs)
    suffices hempty : ∀ u, u ∉ q.rows from hempty _ hmem
    clear hmem
    induction hq with
    | refl =>
      intro u hu
      obtain ⟨i, -, -⟩ := Finset.mem_image.mp hu
      exact hr₀ _ (hsr i)
    | tail _ hst ih =>
      cases hst with
      | fd _ _ hu => exact (ih _ hu).elim
      | @jd j' _ hj' _ hcov =>
        rcases hl : j'.schemes with _ | ⟨X, l⟩
        · have h : joinProjections j'.schemes r = r := hJr j' hj'
          rw [hl] at h
          exact (hr₀ (fun _ => none) (h ▸ Finset.mem_singleton_self _)).elim
        · obtain ⟨w, hw, -⟩ := hcov X (hl ▸ List.mem_cons_self)
          exact (ih w hw).elim
  · obtain ⟨d₀⟩ := hD
    choose f hf using fun b => Option.isSome_iff_exists.mp ((htU b).2 (Finset.mem_univ b))
    choose g hg using fun i b =>
      Option.isSome_iff_exists.mp ((hr _ (hsr i) b).2 (Finset.mem_univ b))
    let label : A ⊕ (Fin j.schemes.length × A) → V := Sum.elim x fun p => y p.1 p.2
    let value : A ⊕ (Fin j.schemes.length × A) → D := Sum.elim f fun p => g p.1 p.2
    let ν := Function.extend label value fun _ => d₀
    have hν : ∀ a, ν (label a) = value a := hxy.extend_apply value fun _ => d₀
    have hνx : ∀ b, ν (x b) = f b := fun b => hν (.inl b)
    have hνy : ∀ i b, ν (y i b) = g i b := fun i b => hν (.inr (i, b))
    have hνt : valuate ν x = t := funext fun b => by simp [valuate, hνx, hf b]
    have hans : t ∈ (jdTableau j hj x y).answers r := by
      refine ⟨ν, fun u hu => ?_, hνt.symm⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      convert hsr i using 1
      funext b
      by_cases hb : b ∈ j.schemes[i]
      · have hrow := congrFun (valuate_jdRow_restrict x y ν i) b
        rw [hνt, ← hs i] at hrow
        simpa only [Tuple.restrict_apply, hb, ↓reduceIte] using hrow
      · simp only [valuate, hb, ↓reduceIte, hνy, hg i b]
    rw [← answers_eq_of_reflTransGen hq hr hF hJr] at hans
    obtain ⟨ν', hrows, rfl⟩ := hans
    exact hrows _ hmem

/-- **Implication of a join dependency by the chase.** Over a finite attribute type `A` with
decidable equality, linearly ordered variables `V` and values `D` with decidable equality, with
an embedding `e : V ↪ D`, let `F` be a finite set of functional dependencies and `J` a finite
set of join dependencies, let every join dependency of `J` and the join dependency `j` be over
`A` (`IsOver Finset.univ`), and let the distinguished variables `x` and the nondistinguished
variables `y` be pairwise distinct (the map `Sum.elim x (fun p => y p.1 p.2)` is injective). For
every terminal tableau query `q` reached from `jdTableau j hj x y` by finitely many chase steps
for `F` and `J`, `F` and `J` imply `j` over `A` with values in `D` if and only if the summary of
`q` is one of its rows. -/
theorem impliesJD_iff_summary_mem (e : V ↪ D) (hJ : ∀ j' ∈ J, j'.IsOver Finset.univ)
    {j : JD A} (hj : j.IsOver Finset.univ) {x : A → V} {y : Fin j.schemes.length → A → V}
    (hxy : Function.Injective (Sum.elim x fun p : Fin j.schemes.length × A => y p.1 p.2))
    {q : TableauQuery A V A}
    (hq : Relation.ReflTransGen (ChaseStep F J) (jdTableau j hj x y) q)
    (ht : IsTerminal F J q) : ImpliesJD D Finset.univ F J j ↔ q.summary ∈ q.rows := by
  refine ⟨fun himp => ?_, impliesJD_of_summary_mem hJ hj hxy hq⟩
  let r := q.rows.image (valuate e)
  have hinj : Function.Injective (some ∘ e) := (Option.some_injective D).comp e.injective
  have hr : IsOver Finset.univ r := by
    intro t htr b
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp htr
    simp [valuate]
  have hF : SatisfiesOn F Finset.univ r := by
    have hSat := ((isTerminal_iff_satisfies hJ q).mp ht).1
    intro X _ Y _ hXY t₁ ht₁ t₂ ht₂ hagree a ha
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp ht₂
    have hag : ∀ b ∈ X, u₁ b = u₂ b := fun b hb => hinj (hagree b hb)
    exact congrArg (some ∘ e) (hXY.sound hSat u₁ hu₁ u₂ hu₂ hag a ha)
  have hJr : ∀ j' ∈ J, j'.HoldsIn r := by
    refine fun j' hj' =>
      Finset.Subset.antisymm (fun t ht' => ?_) (subset_joinProjections hr (hJ j' hj'))
    rw [mem_joinProjections hr j'.schemes fun S _ => Finset.subset_univ _] at ht'
    -- Lift the projected tuples to rows, then use coverage to lift each entry of `t`.
    have hcover : ∀ X ∈ j'.schemes, ∃ w ∈ q.rows, ∀ b ∈ X, some (e (w b)) = t b := by
      intro X hX
      obtain ⟨_, hs, h⟩ := Finset.mem_image.mp (ht'.2 X hX)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨w, hw, fun b hb => by simpa [Tuple.restrict_apply, hb, valuate] using congrFun h b⟩
    choose u hu using fun b => show ∃ v, some (e v) = t b by
      obtain ⟨X, hX, hb⟩ := Finset.mem_sup.mp
        ((List.foldr_sup_eq_sup_toFinset j'.schemes).le ((hJ j' hj').ge (Finset.mem_univ b)))
      obtain ⟨w, -, h⟩ := hcover X (List.mem_toFinset.mp hX)
      exact ⟨w b, h b hb⟩
    refine Finset.mem_image.mpr ⟨u, ?_, funext hu⟩
    by_contra hn
    refine ht _ (.jd hj' hn fun X hX => ?_)
    obtain ⟨w, hw, h⟩ := hcover X hX
    exact ⟨w, hw, fun b hb => hinj ((h b hb).trans (hu b).symm)⟩
  have hans : valuate e q.summary ∈ q.answers r :=
    ⟨e, fun u hu => Finset.mem_image_of_mem _ hu, rfl⟩
  rw [answers_eq_of_reflTransGen hq hr hF hJr] at hans
  obtain ⟨ν', hrows, hsum⟩ := hans
  have hmem : valuate e q.summary ∈ joinProjections j.schemes r := by
    rw [hsum, mem_joinProjections hr j.schemes fun S _ => Finset.subset_univ _,
      show schemaUnion j.schemes = Finset.univ from hj]
    refine ⟨fun b => by simp [valuate], fun S hS => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
    exact Finset.mem_image.mpr ⟨_, hrows _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, hi⟩)),
      valuate_jdRow_restrict x y ν' ⟨i, hi⟩⟩
  have hjr : joinProjections j.schemes r = r := himp.2.2 r hr hF hJr
  obtain ⟨w, hw, h⟩ := Finset.mem_image.mp (hjr.le hmem)
  have : w = q.summary := hinj.comp_left h
  exact this ▸ hw

/-! ### The lossless-join test -/

/-- **Lossless decompositions are implied join dependencies.** For a finite attribute type `A`
with decidable equality, values `D` with decidable equality, a finite set `F` of functional
dependencies and a list `l` of schemes covering `A` (`(⟨l⟩ : JD A).IsOver Finset.univ`), the
decomposition into `l` is lossless for `F` with values in `D` if and only if `F` alone implies
the join dependency `⋈[l]` over `A`. -/
theorem losslessDecomposition_iff_impliesJD {l : List (Finset A)}
    (hl : (⟨l⟩ : JD A).IsOver Finset.univ) :
    LosslessDecomposition D F l ↔ ImpliesJD D Finset.univ F ∅ ⟨l⟩ := by
  constructor
  · intro h
    exact ⟨by simp, hl, fun r hr hF _ => h r hr hF⟩
  · rintro ⟨-, -, h⟩
    intro r hr hF
    exact h r hr hF (by simp)

/-- **Binary losslessness agrees with `LosslessJoin`.** For a finite attribute type `A` with
decidable equality, values `D` with decidable equality, a finite set `F` of functional
dependencies and schemes `R₁`, `R₂` with `R₁ ∪ R₂ = Finset.univ`, the decomposition into the
list `[R₁, R₂]` is lossless for `F` with values in `D` if and only if the binary decomposition
is lossless in the sense of `LosslessJoin`. -/
theorem losslessDecomposition_pair_iff {R₁ R₂ : Finset A} (h : R₁ ∪ R₂ = Finset.univ) :
    LosslessDecomposition D F [R₁, R₂] ↔ LosslessJoin D F R₁ R₂ := by
  simp only [LosslessDecomposition, LosslessJoin, h, joinProjections, List.foldr_cons,
    List.foldr_nil, join_joinUnit]

/-- **The lossless-join tableau test.** Over a finite attribute type `A` with decidable equality,
linearly ordered variables `V` and values `D` with decidable equality, with an embedding
`e : V ↪ D`, let `F` be a finite set of functional dependencies, let the list `l` of schemes
cover `A` and let the distinguished variables `x` and the nondistinguished variables `y` be
pairwise distinct (the map `Sum.elim x (fun p => y p.1 p.2)` is injective). For every terminal
tableau query `q` reached from `jdTableau ⟨l⟩ hl x y` by finitely many chase steps for `F` (and
no join dependencies), the decomposition into `l` is lossless for `F` with values in `D` if and
only if the summary of `q`, the row of distinguished variables, is one of its rows. -/
theorem losslessDecomposition_iff_summary_mem (e : V ↪ D) {l : List (Finset A)}
    (hl : (⟨l⟩ : JD A).IsOver Finset.univ) {x : A → V} {y : Fin l.length → A → V}
    (hxy : Function.Injective (Sum.elim x fun p : Fin l.length × A => y p.1 p.2))
    {q : TableauQuery A V A}
    (hq : Relation.ReflTransGen (ChaseStep F ∅) (jdTableau ⟨l⟩ hl x y) q)
    (ht : IsTerminal F ∅ q) : LosslessDecomposition D F l ↔ q.summary ∈ q.rows := by
  exact (losslessDecomposition_iff_impliesJD hl).trans
    (impliesJD_iff_summary_mem e (by simp) hl hxy hq ht)

end Cslib.Databases.TableauChase
