/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeChildDisplayCounts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
**Orders obtained by choosing one of two attachment positions.** The positions of a symbol
form an interval. Distinct choices may induce the same order; only their induced strict order
on the symbols is counted.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, ladder cores)][atlasTreeChildDisplayCounts].
-/

namespace Domains.Biology.Phylogenetics.SpineOrderRigidity

open Domains.Biology.Phylogenetics.TreeChildDisplayCounts

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → Bool → ℕ)

private abbrev proj (S : Finset I) (s : I → Bool) := (S ×ˢ S).filter fun ij =>
  p ij.1 (s ij.1) < p ij.2 (s ij.2)

/-- **Order records on selected symbols.** For $S$ a finite set of symbols with two positions
$p_i(0),p_i(1)$ each, take the family of strict orders on $S$ obtained by independently choosing
one of the positions for every symbol. A record contains $(i,j)$ exactly when the chosen position
of $i$ precedes that of $j$.
For a choice $s$, the record is $R_s=\{(i,j)\in S^2:p_i(s_i)<p_j(s_j)\}$; the family is
$\{R_s:s\in\{0,1\}^I\}$.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, ladder cores)][atlasTreeChildDisplayCounts]. -/
@[expose] public def orders (S : Finset I) : Finset (Finset (I × I)) :=
  Finset.univ.image fun s : I → Bool => (S ×ˢ S).filter fun ij => p ij.1 (s ij.1) < p ij.2 (s ij.2)

private abbrev Over (i j : I) := i ≠ j ∧ p i false < p j true ∧ p j false < p i true
private abbrev Inside (i j : I) (b : Bool) := p i false < p j b ∧ p j b < p i true
private abbrev Ends (x : I × I) : Finset I := {x.1, x.2}
private abbrev Legal (M : Finset (I × I)) :=
  (∀ e ∈ M, Over p e.1 e.2) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (Ends e) (Ends f)

omit [Fintype I] in
private theorem matching_exists [Finite I] : ∃ M : Finset (I × I), Legal p M ∧
    ∀ P : Finset (I × I), Legal p P → P.card ≤ M.card := by
  classical
  have fin : Fintype I := Fintype.ofFinite _
  obtain ⟨M, hM, maximal⟩ := Finset.exists_max_image
    (Finset.univ.filter (Legal p)) Finset.card (show _ from ⟨∅, by simp [Legal]⟩)
  exact ⟨M, (Finset.mem_filter.mp hM).2, fun P h => maximal P (by simpa using h)⟩

private abbrev Unmatched (M : Finset (I × I)) (i : I) := ∀ e ∈ M, i ∉ Ends e

omit [Fintype I] in
private theorem extend_matching {M : Finset (I × I)} (ok : Legal p M)
    {v : I × I} (ad : Over p v.1 v.2) (fresh : ∀ e ∈ M, Disjoint (Ends v) (Ends e)) :
    Legal p (insert v M) := by
  constructor
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | mem
    · exact ad
    · exact ok.1 _ mem
  · intro e he f hf ne
    rcases Finset.mem_insert.mp he with rfl | h
    · rcases Finset.mem_insert.mp hf with rfl | j
      · exact (ne rfl).elim
      · exact fresh _ j
    · rcases Finset.mem_insert.mp hf with rfl | j
      · exact (fresh _ h).symm
      · exact ok.2 _ h _ j ne

omit [Fintype I] in
private theorem separated_free {M : Finset (I × I)} (ok : Legal p M)
    (maximal : ∀ P : Finset (I × I), Legal p P → P.card ≤ M.card)
    {u v : I} (hu : Unmatched M u) (hv : Unmatched M v) : ¬ Over p u v := by
  intro h
  have ext := extend_matching p ok (v := (u,v)) h (fun e he =>
    Finset.disjoint_left.mpr (by simpa [Ends] using And.intro (hu _ he) (hv _ he)))
  have out : (u,v) ∉ M := fun he => hu _ he (by simp [Ends])
  have card := maximal _ ext
  rw [Finset.card_insert_of_notMem out] at card
  omega

omit [Fintype I] in
private theorem no_augment {M : Finset (I × I)} (ok : Legal p M)
    (maximal : ∀ P : Finset (I × I), Legal p P → P.card ≤ M.card) {e : I × I} (he : e ∈ M)
    {u v : I} (hu : Unmatched M u) (hv : Unmatched M v) (uv : u ≠ v)
    (left : Over p u e.1) (right : Over p v e.2) : False := by
  classical
  set M₀ := M.erase e with h₀
  have sub : M₀ ⊆ M := Finset.erase_subset _ _
  have legal : Legal p M₀ := ⟨fun i hi => ok.1 _ (sub hi),
    fun i hi j hj => ok.2 _ (sub hi) _ (sub hj)⟩
  have away (d : I × I) (hd : d ∈ M₀) : Disjoint (Ends e) (Ends d) :=
    ok.2 _ he _ (sub hd) (Finset.ne_of_mem_erase hd).symm
  have fresh₁ (d : I × I) (hd : d ∈ M₀) : Disjoint (Ends (u,e.1)) (Ends d) := by
    apply Finset.disjoint_left.mpr
    have f := Finset.disjoint_left.mp (away d hd) (show e.1 ∈ Ends e by simp [Ends])
    simpa [Ends] using And.intro (hu d (sub hd)) f
  have fresh₂ (d : I × I) (hd : d ∈ M₀) : Disjoint (Ends (v,e.2)) (Ends d) := by
    apply Finset.disjoint_left.mpr
    have f := Finset.disjoint_left.mp (away d hd) (show e.2 ∈ Ends e by simp [Ends])
    simpa [Ends] using And.intro (hv d (sub hd)) f
  have nev : v ≠ e.1 := fun a => hv e he (by simp [Ends, a])
  have neu : e.2 ≠ u := fun a => hu e he (by simp [Ends, ← a])
  have nab := (ok.1 e he).1
  have twins : Disjoint (Ends (v,e.2)) (Ends (u,e.1)) := by
    simp [Ends, uv, Ne.symm nev, Ne.symm neu, nab]
  have big := extend_matching p (extend_matching p legal left fresh₁) right (fun d hd =>
    (Finset.mem_insert.mp hd).elim (fun h => h ▸ twins) (fresh₂ d))
  have out₁ : (u,e.1) ∉ M₀ := fun h => hu _ (sub h) (by simp [Ends])
  have out₂ : (v,e.2) ∉ insert (u,e.1) M₀ := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => uv (congrArg Prod.fst h).symm, fun h => hv _ (sub h) (by simp [Ends])⟩
  have hc := maximal _ big
  rw [Finset.card_insert_of_notMem out₂, Finset.card_insert_of_notMem out₁, h₀,
    Finset.card_erase_of_mem he] at hc
  omega

omit [Fintype I] [DecidableEq I] in
private theorem over_swap {a b : I} (h : Over p a b) : Over p b a := ⟨h.1.symm, h.2.2, h.2.1⟩

omit [Fintype I] [DecidableEq I] in
private theorem point_over (asc : ∀ i, p i false < p i true) {u v : I} {b : Bool}
    (h : Inside p u v b) : Over p u v := by
  have hu := asc u
  have hv := asc v
  cases b <;> unfold Inside at h <;>
    exact ⟨fun he => by subst v; omega, by omega, by omega⟩

omit [Fintype I] [DecidableEq I] in
private theorem shared_point {a b v : I} {c : Bool} (ne : a ≠ b) (ha : Inside p a v c)
    (hb : Inside p b v c) : Over p a b := ⟨ne, ha.1.trans hb.2, hb.1.trans ha.2⟩

private inductive Cell (S : Finset I) : Prop where
  | pair (a b : I) (over : Over p a b) (eq : S = {a,b})
  | triple (a b x : I) (over : Over p a b) (xa : x ≠ a) (xb : x ≠ b)
      (hit : ∃ c, Inside p x b c) (eq : S = {a,b,x})
  | four (a b x y : I) (over : Over p a b) (hx : Inside p x b false) (hy : Inside p y b true)
      (free : ¬ Over p x y) (f₁ : ¬ Over p a x) (f₂ : ¬ Over p a y)
      (xa : x ≠ a) (ya : y ≠ a) (xy : x ≠ y) (eq : S = {a,b,x,y})

omit [Fintype I] in
private theorem classify_cell {M : Finset (I × I)} (ok : Legal p M)
    (maximal : ∀ P : Finset (I × I), Legal p P → P.card ≤ M.card) (asc : ∀ i, p i false < p i true)
    {e : I × I} (he : e ∈ M) (S : Finset I) (ends : Ends e ⊆ S)
    (other : ∀ i ∈ S, i ∉ Ends e → Unmatched M i ∧
      ∃ c ∈ Ends e, ∃ b, Inside p i c b) : Cell p S := by
  classical
  have inside : ∀ a ∈ Ends e, ∀ b ∈ Ends e, a ≠ b → Over p a b := by
    have up := ok.1 _ he
    have dn := over_swap p up
    simp only [Ends, Finset.mem_insert, Finset.mem_singleton]
    grind
  by_cases existsX : ∃ i ∈ S, i ∉ Ends e
  · obtain ⟨x, xs, xo⟩ := existsX
    obtain ⟨xu, b, be, c, xb⟩ := other x xs xo
    obtain ⟨a, ea, eb, ne, pair⟩ : ∃ a, a ∈ Ends e ∧ b ∈ Ends e ∧ a ≠ b ∧ Ends e = {a,b} := by
      have neq := (ok.1 _ he).1
      rcases Finset.mem_insert.mp be with h | h
      · subst b; exact ⟨e.2, by simp [Ends], by simp [Ends], neq.symm, Finset.pair_comm ..⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact ⟨e.1, by simp [Ends], by simp [Ends], neq, rfl⟩
    have xa : x ≠ a := fun h => xo (h ▸ ea)
    have xn : x ≠ b := fun h => xo (h ▸ eb)
    by_cases existsY : ∃ i ∈ S, i ∉ Ends e ∧ i ≠ x
    · obtain ⟨y, ys, yo, yx⟩ := existsY
      have nonaug {u v : I} (hu : Unmatched M u) (hv : Unmatched M v) (uv : u ≠ v) :
          Over p u a → Over p v b → False := by
        rcases Finset.mem_insert.mp ea with h | h
        · have z : b = e.2 := by
            rcases Finset.mem_insert.mp eb with hh | hh
            · exact (ne (h.trans hh.symm)).elim
            · exact Finset.mem_singleton.mp hh
          subst a b
          exact no_augment p ok maximal he hu hv uv
        · have z := Finset.mem_singleton.mp h
          have w : b = e.1 := by
            rcases Finset.mem_insert.mp eb with hh | hh
            · exact hh
            · exact (ne (z.trans (Finset.mem_singleton.mp hh).symm)).elim
          subst a b
          exact fun h₁ h₂ => no_augment p ok maximal he hv hu uv.symm h₂ h₁
      obtain ⟨yu, d, de, bit, yh⟩ := other y ys yo
      have db : d = b := by
        have mem := pair ▸ de
        rcases Finset.mem_insert.mp mem with h | h
        · subst d; exact (nonaug yu xu yx (point_over p asc yh) (point_over p asc xb)).elim
        · exact Finset.mem_singleton.mp h
      subst d
      have xy := yx.symm
      have sep := separated_free p ok maximal xu yu
      have opp : c ≠ bit := fun hh => sep (shared_point p xy (hh ▸ xb) yh)
      have ax : ¬ Over p a x := fun h => nonaug xu yu xy (over_swap p h) (point_over p asc yh)
      have ay : ¬ Over p a y := fun h => nonaug yu xu yx (over_swap p h) (point_over p asc xb)
      have every {z : I} (zs : z ∈ S) (zo : z ∉ Ends e) : z = x ∨ z = y := by
        by_contra! nz
        obtain ⟨zu, t, te, bool, zh⟩ := other z zs zo
        rcases Finset.mem_insert.mp (pair ▸ te) with ht | ht
        · subst t; exact nonaug zu xu nz.1 (point_over p asc zh) (point_over p asc xb)
        · obtain rfl := Finset.mem_singleton.mp ht
          by_cases eq : bool = c
          · exact separated_free p ok maximal zu xu (shared_point p nz.1 (eq ▸ zh) xb)
          · have eq' : bool = bit := by
              revert opp eq; cases c <;> cases bit <;> cases bool <;> decide
            exact separated_free p ok maximal zu yu (shared_point p nz.2 (eq' ▸ zh) yh)
      have eqs : S = {a,b,x,y} := by
        ext z
        have ma := ends ea
        have mb := ends eb
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases zo : z ∈ Ends e
        · have mem := pair ▸ zo
          simp only [Finset.mem_insert, Finset.mem_singleton] at mem
          grind
        · grind
      have ya : y ≠ a := fun hh => yo (hh ▸ ea)
      cases c <;> cases bit <;> try exact (opp rfl).elim
      · exact Cell.four a b x y (inside a ea b eb ne) xb yh sep ax ay xa ya xy eqs
      · exact Cell.four a b y x (inside a ea b eb ne) yh xb (fun h => sep (over_swap p h))
          ay ax ya xa yx (by simpa only [Finset.pair_comm x y] using eqs)
    · apply Cell.triple a b x (inside a ea b eb ne) xa xn ⟨c, xb⟩
      ext z
      have ma := ends ea
      have mb := ends eb
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases zo : z ∈ Ends e
      · have mem := pair ▸ zo
        simp only [Finset.mem_insert, Finset.mem_singleton] at mem
        grind
      · grind
  · exact Cell.pair e.1 e.2 (ok.1 _ he) (Finset.Subset.antisymm (fun i hi =>
      by_contra fun h => existsX ⟨i, hi, h⟩) ends)

private abbrev Fiber {K : Type*} [DecidableEq K] (home : I → K) (v : K) :=
  Finset.univ.filter fun i => home i = v

private theorem grouping (asc : ∀ i, p i false < p i true) (valid : ∀ i, ∃ j c, Inside p i j c) :
    ∃ M : Finset (I × I), ∃ own : I → M, ∀ v, Cell p (Fiber own v) := by
  classical
  obtain ⟨M, ok, mx⟩ := matching_exists p
  have find (i : I) : ∃ e : M, i ∈ Ends e.val ∨ Unmatched M i ∧
      ∃ j ∈ Ends e.val, ∃ c, Inside p i j c := by
    by_cases h : Unmatched M i
    · obtain ⟨j, c, hit⟩ := valid i
      have notfree : ¬ Unmatched M j := fun hj => separated_free p ok mx h hj (point_over p asc hit)
      unfold Unmatched at notfree
      push Not at notfree
      obtain ⟨e, he, hj⟩ := notfree
      exact ⟨⟨e, he⟩, .inr ⟨h, j, hj, c, hit⟩⟩
    · unfold Unmatched at h
      push Not at h
      obtain ⟨e, he, hi⟩ := h
      exact ⟨⟨e, he⟩, .inl hi⟩
  choose own ho using find
  refine ⟨M, own, fun e => classify_cell p ok mx asc e.property _ ?_ ?_⟩
  · intro i hi
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases ho i with left | right
    · by_contra ne
      exact Finset.disjoint_left.mp (ok.2 _ (own i).property _ e.property
        (fun h => ne (Subtype.ext h))) left hi
    · exact (right.1 _ e.property hi).elim
  · intro i hs out
    obtain rfl : own i = e := (Finset.mem_filter.mp hs).2
    exact (ho i).resolve_left out

omit [Fintype I] [DecidableEq I] in
private theorem proj_congr {S : Finset I} {x y : I → Bool} (eqv : ∀ a ∈ S, ∀ b ∈ S,
    (p a (x a) < p b (x b) ↔ p a (y a) < p b (y b))) : proj p S x = proj p S y := by
  ext ⟨a,b⟩
  simp only [proj, Finset.mem_filter, Finset.mem_product]
  exact and_congr_right fun h => eqv a h.1 b h.2

private theorem proj_restrict (S : Finset I) (s : I → Bool) :
    proj p Finset.univ s ∩ (S ×ˢ S) = proj p S s := by
  ext ⟨a,b⟩
  simp [proj, and_comm]

private abbrev restrictRec {K : Type*} [DecidableEq K] (home : I → K)
    (rec : orders p Finset.univ) (v : K) : orders p (Fiber home v) :=
  ⟨rec.val ∩ (Fiber home v ×ˢ Fiber home v), by
    obtain ⟨x, _, h⟩ := Finset.mem_image.mp rec.property
    exact h ▸ proj_restrict p (Fiber home v) x ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

private theorem restrict_onto {K : Type*} [DecidableEq K] (home : I → K) :
    Function.Surjective (restrictRec p home) := by
  classical
  intro code
  choose x hx he using fun v => Finset.mem_image.mp (code v).property
  set mix := fun i => x (home i) i with hm
  refine ⟨⟨proj p Finset.univ mix, Finset.mem_image_of_mem _ (Finset.mem_univ mix)⟩, funext ?_⟩
  intro v
  apply Subtype.ext
  change proj p Finset.univ mix ∩ _ = _
  rw [proj_restrict, ← he v]
  apply proj_congr
  intro a ha b hb
  simp only [hm, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]

private abbrev NoLoss {K : Type*} [DecidableEq K] (home : I → K) :=
  ∀ x y : I → Bool, (∀ v, proj p (Fiber home v) x = proj p (Fiber home v) y) →
    proj p Finset.univ x = proj p Finset.univ y

private theorem noLoss_of_card {K : Type*} [Fintype K] [DecidableEq K] (home : I → K)
    (card : (orders p Finset.univ).card ≤ ∏ v, (orders p (Fiber home v)).card) :
    NoLoss p home := by
  classical
  have hc : Fintype.card ↥(orders p Finset.univ) ≤
      Fintype.card ((v : K) → orders p (Fiber home v)) := by
    simpa only [Fintype.card_coe, Fintype.card_pi] using card
  have sur := restrict_onto p home
  have inj := ((Fintype.bijective_iff_surjective_and_card (restrictRec p home)).mpr
    ⟨sur, le_antisymm hc (Fintype.card_le_of_surjective _ sur)⟩).injective
  intro x y h
  apply congrArg Subtype.val (α := ↥(orders p Finset.univ)) (inj (a₁ := ⟨_,
    Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩) (a₂ := ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ y)⟩) ?_)
  exact funext fun v => Subtype.ext ((proj_restrict p _ x).trans ((h v).trans
    (proj_restrict p _ y).symm))

private abbrev Encloses (i j : I) := p i false < p j false ∧ p j true < p i true

omit [DecidableEq I] in
private theorem no_silent {K : Type*} [DecidableEq K] (home : I → K) (faith : NoLoss p home)
    (inject : Function.Injective (fun a : I × Bool => p a.1 a.2)) {i j : I} {bit : Bool}
    (hit : Inside p i j bit) (clean : ∀ a, home a = home i → ¬ Encloses p i a) :
    home j = home i := by
  classical
  by_contra apart
  have ji : j ≠ i := fun eq => apart (congrArg home eq)
  set rest := fun a => if a = j then bit else decide (p i false < p a false) with hr
  have avoid (a : I) (group : home a = home i) (ne : a ≠ i) :
      p a (rest a) < p i false ∨ p i true < p a (rest a) := by
    have aj : a ≠ j := fun eq => apart (eq ▸ group)
    have left : p a false ≠ p i false := fun eq => ne (congrArg Prod.fst
      (inject (a₁ := (a,false)) (a₂ := (i,false)) eq))
    have right : p a true ≠ p i true := fun eq => ne (congrArg Prod.fst
      (inject (a₁ := (a,true)) (a₂ := (i,true)) eq))
    have no := clean a group
    unfold Encloses at no
    by_cases lt : p i false < p a false <;> simp [hr, aj, lt] <;> omega
  set x := Function.update rest i false with hx
  set y := Function.update rest i true with hy
  have localEq (v : K) : proj p (Fiber home v) x = proj p (Fiber home v) y := by
    apply proj_congr
    intro a ha b hb
    have av := (Finset.mem_filter.mp ha).2
    have bv := (Finset.mem_filter.mp hb).2
    by_cases ai : a = i <;> by_cases bi : b = i
    · subst a b; simp
    · subst a
      have h := avoid b (bv.trans av.symm) bi
      simp only [hx, hy, Function.update_self, Function.update_of_ne bi]
      have inc : p i false < p i true := by have lo := hit.1; have hi := hit.2; omega
      omega
    · subst b
      have h := avoid a (av.trans bv.symm) ai
      simp only [hx, hy, Function.update_self, Function.update_of_ne ai]
      have inc : p i false < p i true := by have lo := hit.1; have hi := hit.2; omega
      omega
    · simp [hx, hy, ai, bi]
  have eq := faith x y localEq
  have rel := Finset.ext_iff.mp eq (i,j)
  simp only [proj, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
    hx, hy, Function.update_self, Function.update_of_ne ji] at rel
  simp only [hr, ↓reduceIte] at rel
  exact (not_lt_of_ge hit.2.le) (rel.mp hit.1)

private theorem reindex {d : ℕ} {S : Finset I} (lab : Fin d → I) (cover : Finset.univ.image lab = S)
    (inj : Function.Injective lab) (q : Fin d → Bool → ℕ)
    (compare : ∀ a b i j, (q a i < q b j ↔ p (lab a) i < p (lab b) j)) :
    (orders p S).card = (orders q Finset.univ).card := by
  classical
  set pull := fun rec : Finset (I × I) => Finset.univ.filter fun z : Fin d × Fin d =>
    (lab z.1, lab z.2) ∈ rec with hp
  have member (a : Fin d) : lab a ∈ S := cover ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have pull_proj (s : I → Bool) : pull (proj p S s) = proj q Finset.univ (s ∘ lab) := by
    ext ⟨a,b⟩
    simp [hp, proj, member, compare]
  apply Finset.card_bij (fun a _ => pull a)
  · rintro _ h
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
    exact pull_proj s ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (s ∘ lab))
  · rintro a ma b mb eq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ma
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp mb
    apply proj_congr
    intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (cover ▸ hu)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (cover ▸ hv)
    simpa [hp, proj, member] using Finset.ext_iff.mp eq (i,j)
  · rintro a ma
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ma
    set s := Function.extend lab x (fun _ => false) with hs
    have eq : s ∘ lab = x := funext fun i => inj.extend_apply x (fun _ => false) i
    exact ⟨proj p S s, Finset.mem_image_of_mem _ (Finset.mem_univ s),
      (pull_proj s).trans (congrArg (proj q Finset.univ) eq)⟩

omit [DecidableEq I] [Fintype I] in
private theorem normalize {d : ℕ} (lab : Fin d → I) (hi : Function.Injective lab)
    (unique : Function.Injective (fun a : I × Bool => p a.1 a.2)) :
    ∃ q : Fin d → Bool → Fin (2 * d), ∀ a b i j, q a i < q b j ↔ p (lab a) i < p (lab b) j := by
  classical
  set v := fun t : Fin d × Bool => p (lab t.1) t.2 with hv
  have vi : Function.Injective v := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    have eq := unique (a₁ := (lab a,i)) (a₂ := (lab b,j)) he
    exact Prod.ext (hi (congrArg Prod.fst eq)) (congrArg (fun t : I × Bool => t.2) eq)
  set Q := Finset.univ.image v with hQ
  have size : Q.card = 2 * d := by simp [hQ, Finset.card_image_of_injective _ vi, mul_comm]
  have mem (a : Fin d × Bool) : v a ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  exact ⟨fun a i => (Q.orderIsoOfFin size).symm ⟨v (a,i), mem _⟩, fun a b i j =>
    (Q.orderIsoOfFin size).symm.lt_iff_lt⟩

private abbrev Diagram₃ (a b c : I) := p a false < p b false ∧ p b false < p a true ∧
  p a true < p c false ∧ p c false < p b true ∧ p b true < p c true

private def tab3 {n : ℕ} (a A b B x X : Fin n) (r : Fin 3) (v : Bool) : ℕ :=
  if v then (![A,B,X] r).val else (![a,b,x] r).val

private theorem finite_three : ∀ a A : Fin 6, a < A → ∀ b B : Fin 6, b < B → a < B → b < A →
    ∀ x X : Fin 6, x < X → (x < b ∧ b < X ∨ x < B ∧ B < X) →
    [a,A,b,B,x,X].Nodup →
    3 ≤ (orders (tab3 a A b B x X) Finset.univ).card ∧
    ((∀ i : Fin 3, ∃ j : Fin 3, ∃ v : Bool, Inside (tab3 a A b B x X) i j v) →
      (orders (tab3 a A b B x X) Finset.univ).card = 3 →
        ∃ u v w : Fin 3, Diagram₃ (tab3 a A b B x X) u v w) := by decide +kernel

omit [Fintype I] [DecidableEq I] in
private theorem rank_injective {d n : ℕ} (lab : Fin d → I) (q : Fin d → Bool → Fin n)
    (compare : ∀ a b i j, q a i < q b j ↔ p (lab a) i < p (lab b) j)
    (hi : Function.Injective lab) (unique : Function.Injective (fun a : I × Bool => p a.1 a.2)) :
    Function.Injective (fun a : Fin d × Bool => q a.1 a.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  change q a i = q b j at eq
  have same := unique (a₁ := (lab a,i)) (a₂ := (lab b,j)) (le_antisymm
    (le_of_not_gt fun h => (not_lt_of_ge eq.le) ((compare _ _ _ _).mpr h))
    (le_of_not_gt fun h => (not_lt_of_ge eq.ge) ((compare _ _ _ _).mpr h)))
  exact Prod.ext (hi (congrArg Prod.fst same)) (congrArg (fun t : I × Bool => t.2) same)

private abbrev LocalValid (S : Finset I) := ∀ i ∈ S, ∃ j ∈ S, ∃ v, Inside p i j v

/-- **Two-rung order pattern.** A set $S=\{a,b\}$ has lower and upper attachment positions
in the strict order $a_0<b_0<a_1<b_1$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, two-rung cores)][atlasTreeChildDisplayCounts]. -/
@[expose] public def TwoPattern (S : Finset I) : Prop := ∃ a b, S = {a,b} ∧
  p a false < p b false ∧ p b false < p a true ∧ p a true < p b true

/-- **Three-rung order pattern.** A set $S=\{a,b,c\}$ has its six attachment positions
in the strict order $a_0<b_0<a_1<c_0<b_1<c_1$.

Source: [ATLAS, *Sharp lower bound on the number of trees displayed by a tree-child network*
(Theorem, three-rung cores)][atlasTreeChildDisplayCounts]. -/
@[expose] public def ThreePattern (S : Finset I) : Prop := ∃ a b c, S = {a,b,c} ∧
  p a false < p b false ∧ p b false < p a true ∧ p a true < p c false ∧
  p c false < p b true ∧ p b true < p c true

private theorem pair_grade {a b : I} (h : Over p a b) :
    2 ≤ (orders p {a,b}).card ∧ (LocalValid p {a,b} → TwoPattern p {a,b}) := by
  classical
  have ab := h.1
  have h₁ := h.2.1
  have h₂ := h.2.2
  constructor
  · apply Finset.one_lt_card.mpr
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun i => decide (i = b))), _,
      Finset.mem_image_of_mem _ (Finset.mem_univ (fun i => decide (i = a))), ?_⟩
    intro he
    have chosen := Finset.ext_iff.mp he (a,b)
    simp [ab, Ne.symm ab, h₁, not_lt_of_ge h₂.le] at chosen
  · intro loc
    obtain ⟨i, hi, u, hu⟩ := loc a (by simp)
    obtain ⟨j, hj, v, hv⟩ := loc b (by simp)
    have iB : i = b := by
      rcases Finset.mem_insert.mp hi with rfl | same
      · cases u <;> simp [Inside] at hu
      · exact Finset.mem_singleton.mp same
    have jA : j = a := by
      rcases Finset.mem_insert.mp hj with same | hmem
      · exact same
      · obtain rfl := Finset.mem_singleton.mp hmem
        cases v <;> simp [Inside] at hv
    subst i j
    cases u <;> cases v <;> unfold Inside at hu hv <;> first
      | exact ⟨a,b,rfl,by omega,by omega,by omega⟩
      | exact ⟨b,a,Finset.pair_comm ..,by omega,by omega,by omega⟩

omit [Fintype I] [DecidableEq I] in
private theorem vec3_inj {a b x : I} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) :
    Function.Injective (![a,b,x] : Fin 3 → I) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all <;> grind

private theorem three_enum : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (Finset.univ : Finset (Fin 3)) = {i,j,k} := by decide

private theorem triple_grade (asc : ∀ i, p i false < p i true)
    (unique : Function.Injective (fun a : I × Bool => p a.1 a.2)) {a b x : I}
    (ab : Over p a b) (xa : x ≠ a) (xb : x ≠ b) (hit : ∃ c, Inside p x b c) :
    3 ≤ (orders p {a,b,x}).card ∧ (LocalValid p {a,b,x} → (orders p {a,b,x}).card = 3 →
      ThreePattern p {a,b,x}) := by
  classical
  set lab : Fin 3 → I := ![a,b,x] with hl
  have hi : Function.Injective lab := vec3_inj ab.1 xa xb
  have cov : Finset.univ.image lab = {a,b,x} := by simp [Fin.univ_succ, hl]
  obtain ⟨q, ord⟩ := normalize p lab hi unique
  set z := tab3 (q 0 false) (q 0 true) (q 1 false) (q 1 true) (q 2 false) (q 2 true) with hz
  have val (i : Fin 3) (v : Bool) : z i v = (q i v).val := by fin_cases i <;> cases v <;> rfl
  have rel (i j : Fin 3) (u v : Bool) : z i u < z j v ↔ p (lab i) u < p (lab j) v := by
    rw [val, val]
    exact ord i j u v
  have size := reindex p lab cov hi z rel
  have ab₁ := (ord 0 1 false true).mpr ab.2.1
  have ab₂ := (ord 1 0 false true).mpr ab.2.2
  obtain ⟨c, h₁, h₂⟩ := hit
  have hx : q 2 false < q 1 false ∧ q 1 false < q 2 true ∨
      q 2 false < q 1 true ∧ q 1 true < q 2 true := by
    cases c <;> first | exact .inl ⟨(ord ..).mpr h₁, (ord ..).mpr h₂⟩
                       | exact .inr ⟨(ord ..).mpr h₁, (ord ..).mpr h₂⟩
  have nd := (show ([(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)] :
    List (Fin 3 × Bool)).Nodup by decide).map (rank_injective p lab q ord hi unique)
  have test := finite_three _ _ ((ord 0 0 false true).mpr (asc a)) _ _
    ((ord 1 1 false true).mpr (asc b)) ab₁ ab₂ _ _ ((ord 2 2 false true).mpr (asc x)) hx nd
  rw [size]
  refine ⟨test.1, ?_⟩
  intro valid eq
  have local₃ (i : Fin 3) : ∃ j v, Inside z i j v := by
    obtain ⟨n, hn, bit, hlow, hup⟩ := valid (lab i)
      (cov ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (cov ▸ hn)
    exact ⟨j, bit, (rel ..).mpr hlow, (rel ..).mpr hup⟩
  obtain ⟨i,j,k,h1,h2,h3,h4,h5⟩ := test.2 local₃ eq
  have ij : i ≠ j := fun h => h1.ne (congrArg (fun v => z v false) h)
  have ik : i ≠ k := fun h => (h1.trans (h2.trans h3)).ne (congrArg (fun v => z v false) h)
  have jk : j ≠ k := fun h => (h2.trans h3).ne (congrArg (fun v => z v false) h)
  have allThree := three_enum i j k ij ik jk
  refine ⟨lab i, lab j, lab k, ?_, (rel ..).mp h1, (rel ..).mp h2, (rel ..).mp h3,
    (rel ..).mp h4, (rel ..).mp h5⟩
  rw [← cov, allThree]; simp

omit [Fintype I] [DecidableEq I] in
private theorem vec4_inj {a b x y : I} (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a)
    (yb : y ≠ b) (xy : x ≠ y) : Function.Injective (![x,b,a,y] : Fin 4 → I) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp_all <;> grind

private def fourRank (i : Fin 4) (v : Bool) : Fin 8 := if v then ![2,6,4,7] i else ![0,1,3,5] i

private theorem four_grade (asc : ∀ i, p i false < p i true)
    (unique : Function.Injective (fun a : I × Bool => p a.1 a.2)) {a b x y : I}
    (ab : Over p a b) (hx : Inside p x b false) (hy : Inside p y b true) (nxy : ¬ Over p x y)
    (nax : ¬ Over p a x) (nay : ¬ Over p a y) (xa : x ≠ a) (ya : y ≠ a) (xy : x ≠ y) :
    (orders p {a,b,x,y}).card = 4 ∧ ¬ LocalValid p {a,b,x,y} := by
  classical
  have xb := (point_over p asc hx).1
  have yb := (point_over p asc hy).1
  have apart (i j : I) (ne : i ≠ j) (u v : Bool) : p i u ≠ p j v := fun h => ne
    (congrArg Prod.fst (unique (a₁ := (i,u)) (a₂ := (j,v)) h))
  obtain ⟨x0,x1⟩ := hx
  obtain ⟨y0,y1⟩ := hy
  obtain ⟨ne,lt,gt⟩ := ab
  have before : p x true < p a false := by
    have h := apart x a xa true false
    by_contra! no
    exact nax ⟨xa.symm, by omega, x0.trans gt⟩
  have after : p a true < p y false := by
    have h := apart a y ya.symm true false
    by_contra! no
    exact nay ⟨ya.symm, lt.trans y1, by omega⟩
  set v : Fin 8 → ℕ := ![p x false, p b false, p x true, p a false, p a true,
    p y false, p b true, p y true] with hv
  have mono : StrictMono v := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i; fin_cases i <;> solve_by_elim [asc a]
  set lab : Fin 4 → I := ![x,b,a,y] with hl
  have hi : Function.Injective lab := vec4_inj ne xa xb ya yb xy
  have cov : Finset.univ.image lab = {a,b,x,y} := by
    ext i; simp [Fin.univ_succ, hl]; grind
  have val (i : Fin 4) (c : Bool) : v (fourRank i c) = p (lab i) c := by
    fin_cases i <;> cases c <;> rfl
  constructor
  · rw [reindex p lab cov hi (fun i c => (fourRank i c).val) (fun i j u w => ?_)]
    · decide +kernel
    · rw [← val, ← val]; exact mono.lt_iff_lt.symm
  · intro loc
    obtain ⟨j, hj, c, h₁, h₂⟩ := loc a (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> cases c <;> omega

private theorem cell_grade {S : Finset I} (asc : ∀ i, p i false < p i true)
    (unique : Function.Injective (fun a : I × Bool => p a.1 a.2)) (cell : Cell p S) :
    displayBound S.card ≤ (orders p S).card ∧ (LocalValid p S →
      (orders p S).card = displayBound S.card → TwoPattern p S ∨ ThreePattern p S) := by
  rcases cell with ⟨a,b,over,rfl⟩ | ⟨a,b,x,over,xa,xb,hit,rfl⟩ |
    ⟨a,b,x,y,over,hx,hy,no,no₁,no₂,xa,ya,xy,rfl⟩
  · rw [Finset.card_pair over.1]
    have h := pair_grade p over
    exact ⟨h.1, fun v _ => .inl (h.2 v)⟩
  · have card : ({a,b,x} : Finset I).card = 3 := by simp [over.1, xa.symm, xb.symm]
    rw [card]
    have h := triple_grade p asc unique over xa xb hit
    exact ⟨h.1, fun v eq => .inr (h.2 v eq)⟩
  · have xb := (point_over p asc hx).1
    have yb := (point_over p asc hy).1
    have card : ({a,b,x,y} : Finset I).card = 4 := by simp [over.1, xa.symm, ya.symm, xb.symm,
      yb.symm, xy]
    have h := four_grade p asc unique over hx hy no no₁ no₂ xa ya xy
    exact ⟨by rw [card, h.1]; decide, fun v => (h.2 v).elim⟩

private theorem bound_pos (n : ℕ) : 0 < displayBound n := by
  change 0 < if n < 2 then n + 1 else if n % 2 = 0 then 2 ^ (n / 2) else 3 * 2 ^ ((n - 3) / 2)
  split_ifs
  · omega
  · exact Nat.two_pow_pos _
  · exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

private theorem sum_bound {K : Type*} (n : K → ℕ) (S : Finset K) :
    displayBound (∑ i ∈ S, n i) ≤ ∏ i ∈ S, displayBound (n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; decide
  | insert i S h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h]
    exact (displayBound_add_le_mul _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem one_triple {K : Type*} [Fintype K] (n : K → ℕ)
    (exactBound : (∏ i, displayBound (n i)) ≤ displayBound (∑ i, n i))
    {a b : K} (ha : n a = 3) (hb : n b = 3) : a = b := by
  classical
  by_contra ne
  set U := (Finset.univ.erase a).erase b with hU
  have mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_univ _⟩
  have sum : ∑ i, n i = (∑ i ∈ U, n i) + 6 := by
    rw [← Finset.sum_erase_add Finset.univ n (Finset.mem_univ a),
      ← Finset.sum_erase_add _ n mem, ha, hb]
  have prodEq : (∏ i, displayBound (n i)) = (∏ i ∈ U, displayBound (n i)) * 9 := by
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a), ← Finset.prod_erase_mul _ _ mem,
      ha, hb, Nat.mul_assoc]; rfl
  rw [sum, prodEq] at exactBound
  have upper := (displayBound_add_le_mul (∑ i ∈ U, n i) 6).trans (Nat.mul_le_mul_right _
    (sum_bound n U))
  rw [show displayBound 6 = 8 from rfl] at upper
  have nonzero := Finset.prod_pos (s := U) (fun i _ => bound_pos (n i))
  omega

omit [Fintype I] in
private theorem patt_not_nested {S : Finset I} (h : TwoPattern p S ∨ ThreePattern p S)
    {a b : I} (ha : a ∈ S) (hb : b ∈ S) : ¬ Encloses p a b := by
  rcases h with ⟨x,y,rfl,h₁,h₂,h₃⟩ | ⟨x,y,z,rfl,h₁,h₂,h₃,h₄,h₅⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold Encloses <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> unfold Encloses <;> omega

/-- **Rigidity of a minimum family of attachment orders.** In a double-occurrence word, suppose
each interval between the two positions of a symbol contains an endpoint of another symbol.
If the number of distinct orders of the symbols is at most the display bound for their number,
the symbols partition into blocks with patterns $abab$ and $abacbc$, at most one of the latter.
No outside endpoint lies inside any interval of a block.
The hypothesis on cardinality is $|\{R_s\}|\le b(|I|)$ for the set $I$ of symbols.

Source: derived here for [ATLAS, *Sharp lower bound on the number of trees displayed by a
tree-child network* (Theorem, the extremal core shapes)][atlasTreeChildDisplayCounts]. -/
public theorem partition_of_few_orders (asc : ∀ i, p i false < p i true)
    (unique : Function.Injective (fun a : I × Bool => p a.1 a.2))
    (valid : ∀ i, ∃ j v, p i false < p j v ∧ p j v < p i true)
    (few : (orders p Finset.univ).card ≤ displayBound (Fintype.card I)) :
    ∃ M : Finset (I × I), ∃ home : I → M,
      (∀ v, TwoPattern p (Finset.univ.filter fun i => home i = v) ∨
        ThreePattern p (Finset.univ.filter fun i => home i = v)) ∧
      (∀ i j v, p i false < p j v → p j v < p i true → home j = home i) ∧
      ∀ v w, (Finset.univ.filter fun i => home i = v).card = 3 →
        (Finset.univ.filter fun i => home i = w).card = 3 → v = w := by
  classical
  obtain ⟨M, home, cell⟩ := grouping p asc valid
  set n := fun v : M => (Fiber home v).card with hn
  set cnt := fun v : M => (orders p (Fiber home v)).card with hcnt
  have size : (∑ v, n v) = Fintype.card I := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv home)
    simpa only [Fintype.card_sigma, Fintype.card_subtype, hn, Fiber] using h
  have lower (v : M) : displayBound (n v) ≤ cnt v := (cell_grade p asc unique (cell v)).1
  have sub := Finset.prod_le_prod (s := Finset.univ) (fun i _ => lower i)
  have sur := Fintype.card_le_of_surjective _ (restrict_onto p home)
  change _ ≤ _ at sur
  simp only [Fintype.card_pi, Fintype.card_coe] at sur
  have base := sum_bound n Finset.univ
  have first : (orders p Finset.univ).card ≤ ∏ i, cnt i := few.trans (size ▸ base.trans sub)
  have loss := noLoss_of_card p home first
  have each (v : M) : cnt v = displayBound (n v) := by
    by_contra ne
    have strict := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (lower v) (Ne.symm ne))
      (Finset.prod_pos (s := Finset.univ.erase v) (fun i _ => bound_pos (n i)))
    have bound := Nat.mul_le_mul_right (cnt v) (Finset.prod_le_prod (s := Finset.univ.erase v)
      (fun i _ => lower i))
    have imp := strict.trans_le bound
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ v), Finset.prod_erase_mul _ _
      (Finset.mem_univ v)] at imp
    exact imp.not_ge (sur.trans (few.trans (size ▸ base)))
  have localValid (v : M) : LocalValid p (Fiber home v) := by
    intro i hi
    by_contra! none
    have mem : home i = v := (Finset.mem_filter.mp hi).2
    have small (a : I) (ha : home a = home i) : ¬ Encloses p i a := by
      intro contains
      have h := none a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans mem⟩) false
      exact h ⟨contains.1, (asc a).trans contains.2⟩
    obtain ⟨j, c, hit⟩ := valid i
    have same := no_silent p home loss unique hit small
    exact none j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.trans mem⟩) c hit
  have pattern (v : M) := (cell_grade p asc unique (cell v)).2 (localValid v) (each v)
  refine ⟨M, home, pattern, ?_, fun _ _ => one_triple n (sub.trans (sur.trans (size ▸ few)))⟩
  intro i j c h₁ h₂
  apply no_silent p home loss unique ⟨h₁, h₂⟩
  exact fun a ha => patt_not_nested p (pattern (home i)) (by simp [Fiber]) (by simp [Fiber, ha])

end Domains.Biology.Phylogenetics.SpineOrderRigidity
