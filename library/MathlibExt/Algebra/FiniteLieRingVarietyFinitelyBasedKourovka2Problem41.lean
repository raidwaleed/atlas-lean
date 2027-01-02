/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.VarietyIdentitiesSharedDefs
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite Lie rings have a finite basis of identities (Kourovka Notebook Problem 2.41(b))

We prove that finitely many of the identities of a finite Lie ring imply all the others in every Lie
ring.

Source: Kourovka Notebook, Problem 2.41.
UnsolvedMath record UM-00700114 (`KOU-2.41`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Lie ring identities are elements of the free Lie ring `FreeLieAlgebra ℤ ℕ`. The proof works with
bracket terms (`W`), which denote these elements. The helpers are private to this module.

## Proof

Let `A` be a finite Lie ring, and let `M` be a Lie ring that satisfies the identities of `A` in a
bounded number of variables. Write `e y` for the map `(ad y) ^ n`, with `n` as below.

* *Bounded rank* (`finite_table`, `finite_basis_of_rank`). The terms in `N` variables define
  finitely many functions on `A`, so finitely many identities of `A` imply all those in `N`
  variables. It remains to find `N`, depending only on `A`, such that `M` satisfies all identities
  of `A` if it satisfies those in `N` variables.
* *Idempotent powers* (`splits_finite`, `Splits.ker_br`, `Splits.cross`). For some `n > 0` every
  `e y` with `y ∈ A` is idempotent. This is an identity in two variables, so it holds in `M`. The
  kernel of `e y` is a subring, and brackets with its elements preserve the image of `e y`.
* *Marked elements* (`Mark.adv`, `Mark.vanish`). Take finitely many tests `p i ∈ M`. The elements
  that are built by brackets in which every `e (p i)` is applied form an ideal. Let each `p i` be
  the value of a term `w i` at a tuple `b`. If every assignment into `A` makes some `w i` vanish,
  then this ideal is `0`, because a nonzero element of it would give an identity of `A` in few
  variables that fails in `M`.
* *Assignments for tuples* (`simultaneous`, `prime_test`). Say that a tuple `b` in `M` passes if
  there is an assignment `a` into `A` such that `e y = 0` for all values `y` at `b` of terms that
  vanish at `a`. If `b` does not pass, then every assignment `a` has a term that vanishes at `a` and
  whose value `p a` at `b` has `e (p a) ≠ 0`. By the previous step no nonzero element is marked by
  these tests, if `b` is small. This is impossible in two cases. In the first, some term does not
  vanish on `M`, but vanishes on the kernel of every nonzero `e y`: its values are marked by these
  tests (`Tagged.allTags`). In the second, `M` is infinite and every nonzero ideal of `M` has finite
  index: then the tests mark a nonzero element (`prime_marks`).
* *Engel subrings* (`uniform_bound`, `reduce_generators`, `C.top_of_gen`). If `e y` vanishes on a
  subring `B` of `M` for every `y ∈ B`, then the brackets of `d` elements of `B` with a further one
  vanish, where `d` depends only on `A`. For subrings of `A` this is Engel's theorem. In general,
  finitely many elements `b i` of `B` are the values at `b` of terms `r i` such that the values of
  the `r i` at every assignment into `A` generate a subring of `A` of this kind. So the statement
  for the `b i` follows from identities of `A`.
* *A nilpotent ideal* (`kernel_rad`, `collision`, `makeCover`). If all small tuples pass, then `M`
  has an ideal `I` with at most `|A|` cosets such that the brackets of `d` elements of `I` with a
  further one vanish.
* *Identities in the presence of `I`* (`Mix.vanish`, `Cover.law`). Write each variable as `y + z`
  with `y` in a set of at most `|A|` representatives and `z ∈ I`. In the expansion of a term the
  parts with more than `d` factors from `I` vanish. So the value of a term is determined by its
  values at assignments in which at most `d` variables differ from their representatives. These
  take at most `|A| + d` values, so a term that vanishes on `A` vanishes at them, and hence on `M`.
* *Finite `M`* (`finite_law`). By induction on its order `M` satisfies all identities of `A`. If a
  term that vanishes on `A` does not vanish on `M`, then it vanishes on the kernel of every nonzero
  `e y`, which is a proper subring. So the previous steps apply and give a contradiction.
* *Finitely generated `M`* (`prime_nonabelian`, `prime_no_cover`, `locally_finite`). These are
  finite. Otherwise `M` has an infinite quotient `P` in which every nonzero ideal has finite index.
  No nonzero ideal of `P` is abelian. But the centre of a nilpotent ideal `I` as above is an abelian
  ideal of `P`, so `I = 0` and `P` is finite, a contradiction.

A term has finitely many variables. So an identity of `A` can be checked in finitely generated
subrings of `M`, which are finite and satisfy it.
-/

namespace MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41Wanted

open MathlibExt.Algebra.VarietyIdentitiesShared

/-- Kourovka 2.41(b): the variety generated by a finite Lie ring is finitely based. -/
@[expose] public def finiteLieRingVarietyFinitelyBased : Prop :=
  ∀ (L : Type) [LieRing L] [Finite L], LieIdentitiesFinitelyBased L

/-! ### Terms, and the reduction to identities in boundedly many variables -/

open FreeLieAlgebra

/-- Bracket terms in the variables `α`, built from variables and `0` by subtraction and brackets. -/
inductive W (α : Type) where
  | var (i : α)
  | zero
  | sub (u v : W α)
  | br (u v : W α)

variable {α β A M N : Type} [LieRing A] [LieRing M] [LieRing N]

namespace W

/-- The value of a term in the Lie ring `M` under the assignment `x` of its variables. -/
def ev (x : α → M) : W α → M
  | var i => x i
  | zero => 0
  | sub u v => ev x u - ev x v
  | br u v => ⁅ev x u, ev x v⁆

/-- Substitution of terms for the variables of a term. -/
def bind (x : α → W β) : W α → W β
  | var i => x i
  | zero => zero
  | sub u v => sub (bind x u) (bind x v)
  | br u v => br (bind x u) (bind x v)

@[simp] lemma ev_bind (x : α → W β) (y : β → M) (w : W α) :
    ev y (bind x w) = ev (fun i => ev y (x i)) w := by
  induction w <;> simp [ev, bind, *]

/-- A homomorphism of Lie rings commutes with the evaluation of terms. -/
lemma hom (g : M →ₗ⁅ℤ⁆ N) (x : α → M) (w : W α) :
    g (ev x w) = ev (g ∘ x) w := by
  induction w <;> simp [ev, LieHom.map_lie, *]

/-- The element of the free Lie ring on `x₀, x₁, …` that a term denotes. -/
noncomputable def free (w : W ℕ) := ev (of ℤ) w

@[simp] lemma lift_free (w : W ℕ) (x : ℕ → M) : lift ℤ x w.free = ev x w := by
  induction w <;> simp_all [free, ev, LieHom.map_lie]

/-- Every element of the free Lie ring is denoted by a term. -/
lemma onto : Function.Surjective free := by
  let T : LieSubalgebra ℤ (FreeLieAlgebra ℤ ℕ) := {
    carrier := Set.range free
    zero_mem' := ⟨zero, rfl⟩
    add_mem' := by
      rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨sub u (sub zero v), by simp [free, ev]⟩
    smul_mem' := by
      let S : AddSubgroup (FreeLieAlgebra ℤ ℕ) := {
        carrier := Set.range free
        zero_mem' := ⟨zero, rfl⟩
        add_mem' := by
          rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
          exact ⟨sub u (sub zero v), by simp [free, ev]⟩
        neg_mem' := by rintro _ ⟨u, rfl⟩; exact ⟨sub zero u, by simp [free, ev]⟩ }
      exact fun c _ h => S.zsmul_mem h c
    lie_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨br u v, rfl⟩ }
  let x : ℕ → T := fun i => ⟨of ℤ i, var i, rfl⟩
  have H : T.incl.comp (lift ℤ x) = LieHom.id := by
    apply FreeLieAlgebra.hom_ext; intro i; simp [x]; rfl
  intro z
  have hz := (lift ℤ x z).property
  change (T.incl.comp (lift ℤ x)) z ∈ T at hz
  rw [H] at hz
  exact hz

end W

open W

/-- Every identity `u = v` of `A` between terms in the variables `α` holds in `M`. -/
def Models (A M α : Type) [LieRing A] [LieRing M] :=
  ∀ u v : W α, (∀ a : α → A, ev a u = ev a v) → ∀ x : α → M, ev x u = ev x v

/-- Let `A` be a finite Lie ring and `α` a finite set. Finitely many identities of `A` in the
variables `α` imply all of them. For terms in these variables define finitely many functions on `A`,
and it suffices to record how subtraction and brackets act on these functions. -/
lemma finite_table (A α : Type) [LieRing A] [Finite A] [Finite α] :
    ∃ B : Finset (W α × W α), (∀ e ∈ B, ∀ x : α → A, ev x e.1 = ev x e.2) ∧
      ∀ (M : Type) [LieRing M], (∀ e ∈ B, ∀ x : α → M, ev x e.1 = ev x e.2) → Models A M α := by
  classical
  let f (w : W α) := fun x : α → A => ev x w
  let g := Set.rangeFactorization f
  let t := Function.surjInv (show Function.Surjective g from Set.rangeFactorization_surjective)
  have ht (i) : g (t i) = i := Function.surjInv_eq _ _
  let norm (w : W α) := t (g w)
  let S : Set (W α) := {zero} ∪ Set.range (@var α) ∪
    Set.range (fun p : Set.range f × Set.range f => sub (t p.1) (t p.2)) ∪
    Set.range (fun p : Set.range f × Set.range f => br (t p.1) (t p.2))
  have hs : S.Finite := (((Set.finite_singleton _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)
  refine ⟨(hs.image (fun w => (w, norm w))).toFinset, ?_, ?_⟩
  · intro e he a
    obtain ⟨w, _, rfl⟩ := (Set.Finite.mem_toFinset _).mp he
    exact congrFun (congrArg Subtype.val (ht (g w))).symm a
  intro M _ h u v huv x
  have hS (w) (hw : w ∈ S) : ev x w = ev x (norm w) :=
    h (w, norm w) ((Set.Finite.mem_toFinset _).mpr ⟨w, hw, rfl⟩) x
  have ht' (w) (a : α → A) : ev a (norm w) = ev a w := congrFun (congrArg Subtype.val (ht (g w))) a
  have he (u v : W α) (h' : ∀ a : α → A, ev a u = ev a v) : norm u = norm v :=
    congrArg t (show g u = g v from Subtype.ext (funext h'))
  have hN (w) : ev x w = ev x (norm w) := by
    induction w with
    | var i => exact hS _ (.inl (.inl (.inr ⟨i, rfl⟩)))
    | zero => exact hS _ (.inl (.inl (.inl rfl)))
    | sub u v hu hv =>
      have hz := hS (sub (norm u) (norm v)) (.inl (.inr ⟨(g u, g v), rfl⟩))
      rw [he (sub (norm u) (norm v)) (sub u v) (by intro a; simp only [ev, ht'])] at hz
      simpa only [ev, hu, hv] using hz
    | br u v hu hv =>
      have hz := hS (br (norm u) (norm v)) (.inr ⟨(g u, g v), rfl⟩)
      rw [he (br (norm u) (norm v)) (br u v) (by intro a; simp only [ev, ht'])] at hz
      simpa only [ev, hu, hv] using hz
  exact (hN u).trans ((congrArg (ev x) (he _ _ huv)).trans (hN v).symm)

/-- If the identities of `A` in the variables `β` hold in `M`, so do those in fewer variables. -/
lemma Models.of_embedding {α β : Type} (h : Models A M β) (j : α ↪ β) : Models A M α := by
  classical
  intro u v he x
  let y : β → M := Function.extend j x (fun _ => 0)
  have hy : (fun i => y (j i)) = x := by funext i; exact j.injective.extend_apply _ _ _
  have H := h (u.bind (var ∘ j)) (v.bind (var ∘ j)) (by intro a; simp only [ev_bind]; exact he _) y
  simpa only [ev_bind, Function.comp_apply, ev, hy] using H

/-- If every Lie ring that satisfies the identities of `A` in `n` variables satisfies all identities
of `A`, then the identities of `A` are finitely based. -/
lemma finite_basis_of_rank (A : Type) [LieRing A] [Finite A] (n : ℕ)
    (hn : ∀ (M : Type) [LieRing M], Models A M (Fin n) → Models A M ℕ) :
    LieIdentitiesFinitelyBased A := by
  classical
  obtain ⟨B, hB, h⟩ := finite_table A (Fin n)
  let j : Fin n → W ℕ := fun i => var i.val
  let pol (e : W (Fin n) × W (Fin n)) := ((e.1.bind j).sub (e.2.bind j)).free
  refine ⟨B.image pol, ?_, ?_⟩
  · intro f hf x
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    simp only [pol, lift_free, ev, ev_bind, sub_eq_zero]; exact hB _ he _
  intro M _ hM f hf y
  have ht : Models A M (Fin n) := by
    apply h
    intro e he x
    let z := Function.extend (@Fin.val n) x (fun _ => 0)
    have hz : (fun i => z i.val) = x := by funext i; exact Fin.val_injective.extend_apply _ _ _
    have hh := hM _ (Finset.mem_image_of_mem pol he) z
    simpa only [pol, lift_free, ev, ev_bind, j, hz, sub_eq_zero] using hh
  obtain ⟨w, rfl⟩ := W.onto f
  rw [lift_free]
  exact hn M ht w zero (fun a => by simpa only [lift_free, ev] using hf a) y

/-! ### Idempotent powers of adjoint maps -/

/-- `adN y n x = ⁅y, ⁅y, …, ⁅y, x⁆…⁆⁆` with `n` brackets: the map `(ad y) ^ n`, applied to `x`. -/
def adN (y : M) : ℕ → M → M
  | 0, x => x
  | n + 1, x => ⁅y, adN y n x⁆

lemma adN_add (y : M) (n : ℕ) (x z : M) : adN y n (x + z) = adN y n x + adN y n z := by
  induction n <;> simp [adN, *, lie_add]

lemma adN_sub (y : M) (n : ℕ) (x z : M) : adN y n (x - z) = adN y n x - adN y n z := by
  induction n <;> simp [adN, *, lie_sub]

@[simp] lemma adN_zero (y : M) (n : ℕ) : adN y n 0 = 0 := by
  induction n <;> simp [adN, *]

lemma adN_iter (y : M) (a b : ℕ) (x : M) : adN y (a + b) x = adN y a (adN y b x) := by
  induction a <;> simp [adN, Nat.succ_add, *]

lemma adN_comm (y : M) (n : ℕ) (x : M) : adN y n ⁅y, x⁆ = ⁅y, adN y n x⁆ := by
  induction n <;> simp [adN, *]

/-- The map `(ad y) ^ n` is idempotent for every `y` in `M`. -/
def Splits (M : Type) [LieRing M] (n : ℕ) := ∀ y x : M, adN y n (adN y n x) = adN y n x

/-- In a finite Lie ring some positive `n` makes `(ad y) ^ n` idempotent for every `y`. -/
lemma splits_finite (A : Type) [LieRing A] [Finite A] : ∃ n, 0 < n ∧ Splits A n := by
  obtain ⟨i, j, hij, e⟩ := (Set.finite_univ (α := A → A → A)).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => fun y : A => adN y n) (fun _ => Set.mem_univ _)
  let d := j - i
  have hd : 0 < d := by unfold d; omega
  have hp (k : ℕ) (hk : i ≤ k) (y x : A) : adN y (k + d) x = adN y k x := by
    have h : adN y i = adN y j := congrFun e y
    rw [show k + d = (k - i) + j by unfold d; omega, adN_iter, ← h, ← adN_iter,
      Nat.sub_add_cancel hk]
  let n := (i + 1) * d
  have hn : i + 1 ≤ n := Nat.le_mul_of_pos_right _ hd
  have aux (k : ℕ) (y x : A) : adN y (n + k * d) x = adN y n x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp _ (by omega), ih]
  exact ⟨n, by omega, fun y x => by rw [← adN_iter]; exact aux (i + 1) y x⟩

variable {n : ℕ}

/-- If some power of `ad y` kills `x`, then so does the idempotent power. -/
lemma Splits.kill (h : Splits M n) (hn : 0 < n) {y x : M} (k : ℕ) (hk : adN y k x = 0) :
    adN y n x = 0 := by
  have h' (j : ℕ) : adN y (n + j * n) x = adN y n x := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm _ n, adN_iter, ih, h]
  have hl : k ≤ n + k * n := le_trans (Nat.le_mul_of_pos_right k (by omega)) (Nat.le_add_left _ _)
  rw [← h' k, ← Nat.sub_add_cancel hl, adN_iter, hk, adN_zero]

/-- The kernel of the idempotent power of `ad y` is closed under brackets. -/
lemma Splits.ker_br (h : Splits M n) (hn : 0 < n) {y x z : M}
    (hx : adN y n x = 0) (hz : adN y n z = 0) : adN y n ⁅x, z⁆ = 0 := by
  suffices H : ∀ a b : ℕ, ∀ u v : M, adN y a u = 0 → adN y b v = 0 → adN y n ⁅u, v⁆ = 0 from
    H n n x z hx hz
  intro a
  induction a with
  | zero => intro b u v hu hv; change u = 0 at hu; simp [hu]
  | succ a ia =>
    intro b
    induction b with
    | zero => intro u v hu hv; change v = 0 at hv; simp [hv]
    | succ b ib =>
      intro u v hu hv
      apply h.kill hn (n + 1)
      rw [adN, ← adN_comm, leibniz_lie, adN_add, ia _ _ _ (by rw [adN_comm]; exact hu) hv,
        ib _ _ hu (by rw [adN_comm]; exact hv), add_zero]

/-- If the idempotent power of `ad y` kills `x` and fixes `z`, then it fixes `⁅x, z⁆`. -/
lemma Splits.cross (h : Splits M n) {y x z : M}
    (hx : adN y n x = 0) (hz : adN y n z = z) : adN y n ⁅x, z⁆ = ⁅x, z⁆ := by
  let q (v : M) := v - adN y n v
  suffices H : ∀ a : ℕ, ∀ u v : M, adN y a u = 0 → adN y n v = v → q ⁅u, v⁆ = 0 from
    (sub_eq_zero.mp (H n x z hx hz)).symm
  intro a
  induction a with
  | zero => intro u v hu _; change u = 0 at hu; simp [q, hu]
  | succ a ih =>
    intro u v hu hv
    have eq (w : M) (hw : adN y n w = w) : q ⁅u, ⁅y, w⁆⁆ = ⁅y, q ⁅u, w⁆⁆ := by
      have h' : ⁅⁅y, u⁆, w⁆ = adN y n ⁅⁅y, u⁆, w⁆ :=
        sub_eq_zero.mp (ih _ w (by rw [adN_comm]; exact hu) hw)
      unfold q
      rw [lie_sub, ← adN_comm, leibniz_lie y u w, adN_add]
      rw [← h', add_sub_add_left_eq_sub]
    have it (k : ℕ) : q ⁅u, adN y k v⁆ = adN y k (q ⁅u, v⁆) := by
      induction k with
      | zero => rfl
      | succ k ik =>
        have hh : adN y n (adN y k v) = adN y k v := by rw [← adN_iter, Nat.add_comm, adN_iter, hv]
        rw [adN, eq _ hh, ik, adN]
    have e := it n
    rw [hv] at e
    rw [e]; simp [q, adN_sub, h _ _]

/-! ### Marked elements -/

section Markers

variable {ι : Type} [DecidableEq ι]

/-- `Mark n p S x`: the element `x` is built from elements of `M` by subtraction, brackets and the
maps `(ad (p i)) ^ n` in such a way that all tests `p i` with `i ∈ S` are used. Applying the map of
a new test `i` adds the mark `i`, a bracket of two values of this map has the mark `i`, and a
bracket of elements with disjoint sets of marks has all their marks. -/
inductive Mark (n : ℕ) (p : ι → M) : Finset ι → M → Prop where
  | triv (x : M) : Mark n p ∅ x
  | zero (S : Finset ι) : Mark n p S 0
  | sub {S : Finset ι} {x z : M} : Mark n p S x → Mark n p S z → Mark n p S (x - z)
  | hit {S : Finset ι} {x : M} (i : ι) : i ∉ S → Mark n p S x →
      Mark n p (insert i S) (adN (p i) n x)
  | pair (i : ι) (x z : M) : Mark n p {i} ⁅adN (p i) n x, adN (p i) n z⁆
  | join {S T : Finset ι} {x z : M} : S.Nonempty → T.Nonempty → Disjoint S T → Mark n p S x →
      Mark n p T z → Mark n p (S ∪ T) ⁅x, z⁆

variable {p : ι → M} {S T : Finset ι} {x z : M}

namespace Mark

lemma neg (a : Mark n p S x) : Mark n p S (-x) := by simpa using sub (zero S) a

lemma add (a : Mark n p S x) (b : Mark n p S z) : Mark n p S (x + z) := by
  simpa using sub a b.neg

lemma single (i : ι) (x : M) : Mark n p {i} (adN (p i) n x) := hit i (by simp) (triv x)

/-- If every `(ad y) ^ n` is idempotent, then the bracket of any element with a value of
`(ad (p i)) ^ n` has the mark `i`. -/
lemma splitHit (h : Splits M n) (i : ι) (x y : M) :
    Mark n p {i} ⁅y, adN (p i) n x⁆ := by
  let a := adN (p i) n y
  have hy : adN (p i) n (y - a) = 0 := by simp [a, adN_sub, h _ _]
  have H := single (p := p) (n := n) i ⁅y - a, adN (p i) n x⁆
  rw [h.cross hy (h _ _)] at H
  simpa only [a, ← add_lie, sub_add_cancel] using H.add (pair i y x)

/-- The statement `Mark.adv`, by induction on the number of marks. -/
lemma adv_aux (h : Splits M n) (k : ℕ) : ∀ {S : Finset ι} {x}, Mark n p S x → S.card ≤ k →
    ∀ y : M, Mark n p S ⁅y, x⁆ := by
  induction k using Nat.strong_induction_on with
  | ind k old =>
    intro S x a
    induction a with
    | triv => exact fun _ _ => triv _
    | zero => intro _ y; rw [lie_zero]; exact zero _
    | sub a b ia ib => intro l y; rw [lie_sub]; exact sub (ia l y) (ib l y)
    | @hit S x i hi a ia =>
      intro l y
      rw [Finset.card_insert_of_notMem hi] at l
      have sm {w} (hw : Mark n p S w) (z) := old S.card l hw le_rfl z
      have H (j : ℕ) : Mark n p S (adN (p i) j x) := by
        induction j with
        | zero => exact a
        | succ _ ih => exact sm ih _
      rcases S.eq_empty_or_nonempty with rfl | hs
      · exact splitHit h i x y
      let v := adN (p i) n y
      have hy : adN (p i) n (y - v) = 0 := by simp [v, adN_sub, h _ _]
      have H₁ := hit i hi (sm (H n) (y - v))
      rw [h.cross hy (h _ _)] at H₁
      have H₂ := join (Finset.singleton_nonempty i) hs (Finset.disjoint_singleton_left.mpr hi)
        (single (p := p) (n := n) i y) (H n)
      rw [Finset.singleton_union] at H₂
      have H₃ := H₁.add H₂
      rw [← add_lie, show y - v + adN (p i) n y = y from sub_add_cancel _ _] at H₃
      exact H₃
    | pair i x z =>
      intro _ y
      let t := ⁅adN (p i) n x, adN (p i) n z⁆
      let v := adN (p i) n y
      have hy : adN (p i) n (y - v) = 0 := by simp [v, adN_sub, h _ _]
      have H₁ : Mark n p {i} ⁅y - v, t⁆ := by
        unfold t
        rw [leibniz_lie]
        have H := pair (p := p) (n := n) i ⁅y - v, adN (p i) n x⁆ z
        have G := pair (p := p) (n := n) i x ⁅y - v, adN (p i) n z⁆
        rw [h.cross hy (h _ _)] at H G
        exact H.add G
      have H₂ : Mark n p {i} ⁅v, t⁆ := by
        rw [← lie_skew]; exact (splitHit h i y t).neg
      have H₃ := H₁.add H₂
      rw [← add_lie, sub_add_cancel] at H₃
      exact H₃
    | join hs ht hd a b ia ib =>
      intro l y
      rw [leibniz_lie]
      exact add (join hs ht hd (ia (le_trans (Finset.card_le_card Finset.subset_union_left) l) y) b)
        (join hs ht hd a (ib (le_trans (Finset.card_le_card Finset.subset_union_right) l) y))

/-- If every `(ad y) ^ n` is idempotent, then brackets with arbitrary elements preserve marks. So
the elements marked by `S` form an ideal. -/
lemma adv (a : Mark n p S x) (h : Splits M n) (y : M) : Mark n p S ⁅y, x⁆ := adv_aux h _ a le_rfl y

/-- Under the same hypothesis a bracket of elements marked by disjoint sets is marked by their
union. -/
lemma merge (h : Splits M n) (d : Disjoint S T) (a : Mark n p S x) (b : Mark n p T z) :
    Mark n p (S ∪ T) ⁅x, z⁆ := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.empty_union]; exact b.adv h _
  rcases T.eq_empty_or_nonempty with rfl | ht
  · rw [Finset.union_empty, ← lie_skew]; exact (a.adv h _).neg
  exact join hs ht d a b

end Mark

/-- The analogue of `Mark` for functions of an assignment `α → M`. Constants and variables have no
tag. -/
inductive Tagged (α : Type) (n : ℕ) (p : ι → M) : Finset ι → ((α → M) → M) → Prop where
  | const (y : M) : Tagged α n p ∅ (fun _ => y)
  | var (a : α) : Tagged α n p ∅ (fun x => x a)
  | zero (S : Finset ι) : Tagged α n p S (fun _ => 0)
  | sub {S : Finset ι} {f g : (α → M) → M} : Tagged α n p S f → Tagged α n p S g →
      Tagged α n p S (fun x => f x - g x)
  | hit {S : Finset ι} {f : (α → M) → M} (i : ι) : i ∉ S → Tagged α n p S f →
      Tagged α n p (insert i S) (fun x => adN (p i) n (f x))
  | join {S T : Finset ι} {f g : (α → M) → M} : Disjoint S T → Tagged α n p S f →
      Tagged α n p T g → Tagged α n p (S ∪ T) (fun x => ⁅f x, g x⁆)

namespace Tagged

variable {f g : (α → M) → M}

lemma add (a : Tagged α n p S f) (b : Tagged α n p S g) : Tagged α n p S (fun x => f x + g x) := by
  simpa using sub a (sub (zero S) b)

/-- If every `(ad y) ^ n` is idempotent, then the values of a function tagged by `S` are marked by
`S`. -/
lemma value (a : Tagged α n p S f) (h : Splits M n) (x : α → M) : Mark n p S (f x) := by
  induction a with
  | var | const => exact .triv _
  | zero => exact .zero _
  | sub _ _ a b => exact .sub a b
  | hit i hi _ a => exact .hit i hi a
  | join d _ _ a b => exact .merge h d a b

/-- The assignment `x` with each value replaced by its component in the kernel of `(ad y) ^ n`. -/
def cut (n : ℕ) (y : M) (x : α → M) := fun a => x a - adN y n (x a)

/-- Let `f` be tagged by `S`, and let `i ∉ S`. After its argument is cut at `p i` the function is
still tagged by `S`, and it differs from `f` by a function tagged by `insert i S`. -/
lemma diff (a : Tagged α n p S f) (i : ι) (hi : i ∉ S) :
    Tagged α n p S (fun x => f (cut n (p i) x)) ∧
    Tagged α n p (insert i S) (fun x => f x - f (cut n (p i) x)) := by
  induction a with
  | var j =>
    have H := hit (n := n) (p := p) i (by simp) (var j)
    have L (k : ℕ) : Tagged α n p ∅ (fun x => adN (p i) k (x j)) := by
      induction k with
      | zero => exact var j
      | succ k ih => simpa only [Finset.empty_union, adN] using join (by simp) (const (p i)) ih
    exact ⟨sub (var j) (L n), by simpa [cut] using H⟩
  | const y => simp only [sub_self]; exact ⟨const y, zero _⟩
  | zero => simp only [sub_zero]; exact ⟨zero _, zero _⟩
  | sub _ _ ia ib =>
    refine ⟨sub (ia hi).1 (ib hi).1, ?_⟩
    simpa only [sub_sub_sub_comm] using sub (ia hi).2 (ib hi).2
  | hit j hj a ia =>
    simp only [Finset.mem_insert, not_or] at hi
    refine ⟨hit j hj (ia hi.2).1, ?_⟩
    rw [Finset.insert_comm]
    simpa only [adN_sub] using hit j (by simp [Ne.symm hi.1, hj]) (ia hi.2).2
  | @join U V u v d a b ia ib =>
    simp only [Finset.mem_union, not_or] at hi
    obtain ⟨a', da⟩ := ia hi.1
    obtain ⟨b', db⟩ := ib hi.2
    refine ⟨join d a' b', ?_⟩
    have L := join (Finset.disjoint_insert_left.mpr ⟨hi.2, d⟩) da b
    have R := join (Finset.disjoint_insert_right.mpr ⟨hi.1, d⟩) a' db
    rw [Finset.insert_union] at L
    rw [Finset.union_insert] at R
    simpa only [sub_lie, lie_sub, sub_add_sub_cancel] using L.add R

/-- If a term vanishes at all assignments cut at a test, for every test, then it is tagged by every
finite set of tests. -/
lemma allTags (w : W α) (e : ∀ (i : ι) (x : α → M), ev (cut n (p i) x) w = 0)
    (S : Finset ι) : Tagged α n p S (fun x => ev x w) := by
  induction S using Finset.induction_on with
  | empty =>
    clear e
    induction w with
    | var i => exact var i
    | zero => exact zero _
    | sub _ _ u v => exact sub u v
    | br _ _ u v => simpa only [Finset.empty_union, ev] using join (by simp) u v
  | insert i S hi ih => simpa only [e, sub_zero] using (diff ih i hi).2

end Tagged

/-- The term `⁅u, ⁅u, …, ⁅u, w⁆…⁆⁆` with `k` brackets. -/
def W.iter (u : W α) : ℕ → W α → W α
  | 0, w => w
  | k + 1, w => br u (W.iter u k w)

@[simp] lemma W.ev_iter (a : α → M) (u v : W α) (k : ℕ) :
    ev a (u.iter k v) = adN (ev a u) k (ev a v) := by induction k <;> simp [iter, ev, adN, *]

open scoped Classical in
/-- Let every test `p i` be the value of a term `w i` at `b`, let `x` be marked by `S`, and let `F`
be additive with `F x ≠ 0`. Then there is a term `u` in the variables `α` and further ones indexed
by `M`, such that `F` does not vanish at the value of `u` in `M`, where the further variables stand
for their indices. At most `max 1 (2 * S.card)` of these matter in `M`, and `u` vanishes at every
assignment into `A` at which some `w i` with `i ∈ S` vanishes. -/
lemma Mark.extract (w : ι → W α) (b : α → M) (hp : ∀ i, p i = ev b (w i))
    (h : Mark n p S x) (hn : 0 < n) (A : Type) [LieRing A]
    (F : M → M) (hF : ∀ a b, F (a - b) = F a - F b) (hx : F x ≠ 0) :
    ∃ (s : Finset M) (u : W (α ⊕ M)), s.card ≤ max 1 (2 * S.card) ∧
      F (ev (Sum.elim b id) u) ≠ 0 ∧
      (∀ z : M → M, (∀ t ∈ s, z t = t) → ev (Sum.elim b z) u = ev (Sum.elim b id) u) ∧
      ∀ (a : α → A) (z : M → A), (∃ i ∈ S, ev a (w i) = 0) →
        ev (Sum.elim a z) u = 0 := by
  induction h generalizing F with
  | triv t => exact ⟨{t}, var (.inr t), by simp, hx, fun z hz => hz t (by simp), by simp⟩
  | zero => exact (hx (by simpa using hF 0 0)).elim
  | @sub S x y a c ia ic =>
    by_cases X : F x = 0
    · exact ic F hF (by intro Y; exact hx (by rw [hF, X, Y, sub_zero]))
    exact ia F hF X
  | @hit S x i hi a ia =>
    obtain ⟨s, u, hs, hu, fu, hw⟩ :=
      ia (fun v => F (adN (p i) n v)) (by intros; rw [adN_sub, hF]) hx
    refine ⟨s, ((w i).bind (var ∘ Sum.inl)).iter n u, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi]; omega
    · simp only [ev_iter, ev_bind, Function.comp_apply, ev, Sum.elim_inl]; rw [← hp]; exact hu
    · intro z hz; simp [ev, fu z hz]
    intro a z hj
    simp only [ev_iter, ev_bind, Function.comp_apply, ev, Sum.elim_inl]
    obtain ⟨j, hj, hj'⟩ := hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hj']; cases n with | zero => omega | succ k => simp [adN]
    · rw [hw a z ⟨_, hj, hj'⟩, adN_zero]
  | pair i x y =>
    let r := (w i).bind (var ∘ (Sum.inl : α → α ⊕ M))
    refine ⟨{x, y}, br (r.iter n (var (.inr x))) (r.iter n (var (.inr y))), ?_, ?_, ?_, ?_⟩
    · simp only [Finset.card_singleton]; exact le_trans (Finset.card_insert_le _ _) (by simp)
    · simpa only [ev, ev_iter, r, ev_bind, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, id_eq,
        ← hp] using hx
    · intro z hz; simp [r, ev, hz x (by simp), hz y (by simp)]
    intro a z h
    simp only [Finset.mem_singleton, exists_eq_left] at h
    cases n with
    | zero => omega
    | succ k => simp [ev, r, h, adN]
  | @join S T x y hs ht hd a c ia ic =>
    obtain ⟨s, u, us, hu, fu, hw⟩ := ia (fun v => F ⁅v, y⁆) (by intros; rw [sub_lie, hF]) hx
    obtain ⟨t, v, vt, hv, fv, hg⟩ :=
      ic (fun z => F ⁅ev (Sum.elim b id) u, z⁆) (by intros; rw [lie_sub, hF]) hu
    refine ⟨s ∪ t, br u v, ?_, hv, ?_, ?_⟩
    · apply le_trans (Finset.card_union_le _ _)
      rw [Finset.card_union_of_disjoint hd]; have := hs.card_pos; have := ht.card_pos; omega
    · intro z hz
      simp only [ev, fu z (fun a ha => hz a (Finset.mem_union_left _ ha)),
        fv z (fun a ha => hz a (Finset.mem_union_right _ ha))]
    intro a z h
    obtain ⟨i, hi, hi'⟩ := h
    rcases Finset.mem_union.mp hi with h | h
    · simp [ev, hw a z ⟨_, h, hi'⟩]
    · simp [ev, hg a z ⟨_, h, hi'⟩]

/-- `M` satisfies the identities of `A` in at most `k` variables. -/
def Rank (A M : Type) [LieRing A] [LieRing M] (k : ℕ) :=
  ∀ (α : Type) [Finite α], Nat.card α ≤ k → Models A M α

/-- It suffices to consider the variables `Fin k`. -/
lemma rank_of_models {k : ℕ} (H : Models A M (Fin k)) : Rank A M k := by
  intro α _ ha
  let := Fintype.ofFinite α
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := α) (β := Fin k)
    (by simpa [Nat.card_eq_fintype_card] using ha)
  exact H.of_embedding j

/-- Let `M` satisfy the identities of `A` in `k` variables, and let every test `p i` be the value of
a term `w i` at `b`. If every assignment into `A` makes some `w i` with `i ∈ S` vanish, and `k` is
large enough, then only `0` is marked by `S`. -/
lemma Mark.vanish [Finite α] {k : ℕ} (r : Rank A M k) (hn : 0 < n) (w : ι → W α)
    (b : α → M) (hp : ∀ i, p i = ev b (w i)) (h : Mark n p S x)
    (size : Nat.card α + max 1 (2 * S.card) ≤ k)
    (bad : ∀ a : α → A, ∃ i ∈ S, ev a (w i) = 0) : x = 0 := by
  classical
  by_contra hx
  obtain ⟨s, u, hs, hu, fu, hw⟩ := h.extract w b hp hn A id (fun _ _ => rfl) hx
  let j : α ⊕ M → W (α ⊕ ↥s) := Sum.elim (var ∘ Sum.inl)
    (fun t => if h : t ∈ s then var (.inr ⟨t, h⟩) else W.zero)
  have hh : Models A M (α ⊕ ↥s) := r _ (by
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe]; omega)
  have ht := hh (u.bind j) W.zero (by
    intro a
    rw [ev_bind]
    let l i := ev a (j (Sum.inl i))
    let m i := ev a (j (Sum.inr i))
    rw [show (fun i => ev a (j i)) = Sum.elim l m by funext i; cases i <;> rfl]
    exact hw l m (bad l)) (Sum.elim b Subtype.val)
  apply hu
  let z t := ev (Sum.elim b Subtype.val) (j (Sum.inr t))
  rw [ev_bind, show (fun i => ev (Sum.elim b Subtype.val) (j i)) = Sum.elim b z by
    funext i; cases i <;> rfl, fu z (by intro t ht; simp [z, j, ht, ev])] at ht
  exact ht

/-- Let every `(ad y) ^ n` on `M` be idempotent, and let `M` satisfy the identities of `A` in `k`
variables. Suppose that the term `f` does not vanish on `M`, but vanishes at all assignments that
are cut at an element `y` with `(ad y) ^ n ≠ 0`. Then every tuple `b` in `M` that is small compared
with `k` has an assignment `a` into `A` such that `(ad (ev b u)) ^ n = 0` for all terms `u` that
vanish at `a`. -/
lemma simultaneous [Finite α] [Finite A] {k : ℕ} (r : Rank A M k) (hn : 0 < n)
    (h : Splits M n) (f : W β) (hf : ∃ x : β → M, ev x f ≠ 0)
    (crit : ∀ y : M, (∃ t, adN y n t ≠ 0) → ∀ x : β → M, ev (Tagged.cut n y x) f = 0)
    (size : Nat.card α + max 1 (2 * Nat.card (α → A)) ≤ k) (b : α → M) :
    ∃ a : α → A, ∀ u : W α, ev a u = 0 → ∀ t, adN (ev b u) n t = 0 := by
  classical
  by_contra! bad
  choose w hw t ht using bad
  let := Fintype.ofFinite (α → A)
  let p (a : α → A) := ev b (w a)
  obtain ⟨x, hx⟩ := hf
  have hm :=
    (Tagged.allTags (n := n) (p := p) f (fun i => crit _ ⟨t i, ht i⟩) Finset.univ).value h x
  exact hx (hm.vanish r hn w b (fun _ => rfl) (by simpa [Nat.card_eq_fintype_card] using size)
    (fun a => ⟨a, Finset.mem_univ _, hw a⟩))

end Markers

/-! ### Engel's theorem with a uniform bound -/

/-- `C S d x`: every bracket `⁅y₁, ⁅y₂, …, ⁅y_d, x⁆…⁆⁆` with `d` factors `yᵢ ∈ S` is zero. -/
def C (S : Set M) : ℕ → M → Prop
  | 0, x => x = 0
  | k + 1, x => ∀ y ∈ S, C S k ⁅y, x⁆

lemma C.z (S : Set M) (k : ℕ) : C S k 0 := by
  induction k <;> simp [C, *]

lemma C.sub {S : Set M} {x y : M} {k} (a : C S k x) (b : C S k y) : C S k (x - y) := by
  induction k generalizing x y with
  | zero => simp_all [C]
  | succ k ih => intro z hz; rw [lie_sub]; exact ih (a _ hz) (b _ hz)

lemma C.add {S : Set M} {x y : M} {k} (a : C S k x) (b : C S k y) : C S k (x + y) := by
  simpa using a.sub ((z S k).sub b)

lemma C.mono {S : Set M} {x : M} {k j} (a : C S k x) (h : k ≤ j) : C S j x := by
  induction k generalizing x j with
  | zero => rw [show x = 0 from a]; exact z _ _
  | succ k ih => cases j with
    | zero => omega
    | succ j => exact fun y hy => ih (a _ hy) (by omega)

/-- Engel's theorem: a finite Lie ring with `(ad x) ^ n = 0` for all `x` is nilpotent. -/
lemma engel_bound (M : Type) [LieRing M] [Finite M]
    (h : ∀ x y : M, adN x n y = 0) : ∃ k, ∀ x : M, C Set.univ k x := by
  have : IsNoetherian ℤ M := isNoetherian_of_finite ℤ M
  have H : LieRing.IsNilpotent M := by
    apply (LieAlgebra.isNilpotent_iff_forall (R := ℤ)).mpr
    intro x
    refine ⟨n, ?_⟩
    have hh (k) (y : M) : ((LieAlgebra.ad ℤ M x) ^ k) y = adN x k y := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, LieAlgebra.ad_apply, adN]
    ext y; rw [hh, h]; rfl
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top ℤ).mp H
  refine ⟨k, ?_⟩
  suffices aux : ∀ j, ∀ x ∈ LieSubmodule.ucs j (⊥ : LieIdeal ℤ M), C Set.univ j x by
    exact fun x => aux k x (by rw [hk]; exact LieSubmodule.mem_top _)
  intro j
  induction j with
  | zero => intro x hx; simpa [C] using hx
  | succ j ih =>
    intro x hx y _
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hx
    exact ih _ (hx y)

/-- The Lie subring generated by the values of `b`. It consists of the values of the terms at
`b`. -/
def gen (b : α → M) : LieSubalgebra ℤ M where
  carrier := Set.range (ev b)
  zero_mem' := ⟨zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨sub x (sub zero y), by simp [ev]⟩
  smul_mem' := by
    let S : AddSubgroup M := {
      carrier := Set.range (ev b)
      zero_mem' := ⟨zero, rfl⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨sub x (sub zero y), by simp [ev]⟩
      neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨sub zero x, by simp [ev]⟩ }
    exact fun c _ h => S.zsmul_mem h c
  lie_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨br x y, rfl⟩

lemma gen_mem (b : α → M) (i) : b i ∈ gen b := ⟨var i, rfl⟩

lemma gen_word (b : α → M) (w) : ev b w ∈ gen b := ⟨w, rfl⟩

lemma adN_coe (S : LieSubalgebra ℤ M) (x y : S) (k : ℕ) :
    (adN x k y : S).val = adN x.val k y.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adN, LieSubalgebra.coe_bracket, ih, adN]

lemma C.coe {S : LieSubalgebra ℤ M} {k} {x : S} (h : C Set.univ k x) : C (S : Set M) k x.val := by
  induction k generalizing x with
  | zero => rw [show x = 0 from h]; rfl
  | succ k ih => intro y hy; exact ih (h ⟨y, hy⟩ trivial)

/-- For all `S ⊆ A` and `x ∈ A`: if for some `k` all brackets of `k` elements of `S` with `x`
vanish, then all brackets of `d` elements of `S` with `x` vanish. -/
def Bound (A : Type) [LieRing A] (d : ℕ) : Prop :=
  ∀ (S : Set A) (x : A), (∃ k, C S k x) → C S d x

/-- A finite Lie ring has such a bound `d`. -/
lemma uniform_bound (A : Type) [LieRing A] [Finite A] : ∃ d, Bound A d := by
  classical
  let t := {z : Set A × A // ∃ k, C z.1 k z.2}
  have H (z : t) : ∃ k, C z.val.1 k z.val.2 := z.property
  choose f hf using H
  let := Fintype.ofFinite t
  refine ⟨Finset.univ.sup f, ?_⟩
  intro S x hx
  exact (hf ⟨(S, x), hx⟩).mono (Finset.le_sup (f := f) (Finset.mem_univ _))

lemma gen_le {b : α → M} (S : LieSubalgebra ℤ M) (h : ∀ i, b i ∈ S) : gen b ≤ S := by
  rintro _ ⟨w, rfl⟩
  induction w with
  | var => exact h _
  | zero => exact S.zero_mem
  | sub _ _ a b => exact S.sub_mem a b
  | br _ _ a b => exact S.lie_mem a b

lemma gen_ad {S : LieSubalgebra ℤ M} {x y : M} (hx : x ∈ S) (hy : y ∈ S) (k) :
    adN x k y ∈ S := by
  induction k with
  | zero => exact hy
  | succ k ih => exact S.lie_mem hx ih

/-- If `(ad x) ^ n` kills the generators `b i`, then it kills the subring that they generate. -/
lemma ker_gen (h : Splits M n) (hn : 0 < n) {b : α → M} {x : M}
    (a : ∀ i, adN x n (b i) = 0) (y) (hy : y ∈ gen b) : adN x n y = 0 := by
  obtain ⟨w, rfl⟩ := hy
  induction w with
  | var => exact a _
  | zero => exact adN_zero _ _
  | sub _ _ u v => rw [ev, adN_sub, u, v, sub_zero]
  | br _ _ u v => exact h.ker_br hn u v

/-- Let every `(ad y) ^ n` on the finite Lie ring `A` be idempotent. Suppose that `(ad y) ^ n` kills
the subring of `M` generated by `b`, for every `y` in it. Then there are terms `r i` with the values
`b i` at `b` such that, for every assignment `a` into `A`, the subring generated by the values of
the `r i` at `a` has the same property. For the proof choose the `r i` such that these subrings are
minimal. -/
lemma reduce_generators [Finite α] [Finite A] (hn : 0 < n) (h : Splits A n) (b : α → M)
    (hb : ∀ y ∈ gen b, ∀ z ∈ gen b, adN y n z = 0) :
    ∃ r : α → W α, (∀ i, ev b (r i) = b i) ∧ ∀ a : α → A,
      ∀ y ∈ gen (fun i => ev a (r i)), ∀ z ∈ gen (fun i => ev a (r i)), adN y n z = 0 := by
  classical
  let E (r : α → W α) := {q : (α → A) × A | q.2 ∈ gen (fun i => ev q.1 (r i))}
  let T := {s | ∃ r, (∀ i, ev b (r i) = b i) ∧ E r = s}
  have ht : T.Nonempty := ⟨E var, var, fun _ => rfl, rfl⟩
  obtain ⟨s, ⟨r, hr, rfl⟩, hs⟩ := (Set.toFinite T).exists_minimal ht
  refine ⟨r, hr, ?_⟩
  intro a y hy z hz
  obtain ⟨u, rfl⟩ := hy
  let v := u.bind r
  let q (i : α) := sub (r i) (v.iter n (r i))
  have hq (i) : ev b (q i) = b i := by
    unfold q; rw [ev, ev_iter, hb _ (gen_word _ _) _ (gen_word _ _), sub_zero, hr]
  have le : E q ⊆ E r := by
    rintro ⟨c, t⟩ ht
    apply gen_le (b := fun i => ev c (q i)) (gen (fun i => ev c (r i))) _ ht
    intro i
    have e : ev c v ∈ gen (fun i => ev c (r i)) := by
      rw [show v = u.bind r from rfl, ev_bind]; exact gen_word _ _
    unfold q; rw [ev, ev_iter]
    exact (gen _).sub_mem (gen_mem _ i) (gen_ad e (gen_mem _ i) _)
  have sub' : E r ⊆ E q := hs (show E q ∈ T from ⟨q, hq, rfl⟩) le
  have hz' : z ∈ gen (fun i => ev a (q i)) := sub' (show (a, z) ∈ E r from hz)
  apply ker_gen h hn _ _ hz'
  intro i
  simp [q, v, ev, adN_sub, h _ _]

variable {d k : ℕ}

/-- Let `b` be as in `reduce_generators`, and let `M` satisfy the identities of `A` in the variables
`α`. Then the brackets of `d` elements of the subring generated by `b` with a further one vanish,
where `d` is the bound for `A`. -/
lemma bounded_Engel [Finite A] [Finite α] (hn : 0 < n) (h : Splits A n)
    (e : Bound A d) (r : Models A M α) (b : α → M)
    (hb : ∀ y ∈ gen b, ∀ z ∈ gen b, adN y n z = 0) :
    ∀ x ∈ gen b, C (gen b : Set M) d x := by
  obtain ⟨g, hg, hg'⟩ := reduce_generators hn h b hb
  have hg₀ : (fun i => ev b (g i)) = b := funext hg
  have tr (j : ℕ) (w : W α) (hw : ∀ a : α → A, C (gen (fun i => ev a (g i)) : Set A) j
      (ev (fun i => ev a (g i)) w)) : C (gen b : Set M) j (ev b w) := by
    induction j generalizing w with
    | zero =>
      have hh := r (w.bind g) zero (fun a => by rw [ev_bind]; exact hw a) b
      rw [ev_bind, hg₀] at hh; exact hh
    | succ j ih =>
      rintro _ ⟨u, rfl⟩
      exact ih (br u w) (fun a => hw a _ (gen_word _ _))
  rintro _ ⟨w, rfl⟩
  apply tr
  intro a
  let c i := ev a (g i)
  obtain ⟨m, hm⟩ := engel_bound (gen c) (by
    intro y z; apply Subtype.ext; rw [adN_coe]; exact hg' a _ y.property _ z.property)
  exact e _ _ ⟨m, (hm ⟨_, gen_word c w⟩).coe⟩

/-- The brackets `⁅r₁, ⁅r₂, …, ⁅rₘ, u⁆…⁆⁆` with `m ≥ 0`, `rᵢ ∈ R` and `u ∈ U`. -/
inductive Orbit (R : Set M) (U : Set M) : M → Prop where
  | base {x : M} : x ∈ U → Orbit R U x
  | step {x y : M} : x ∈ R → Orbit R U y → Orbit R U ⁅x, y⁆

lemma C.weaken {S T : Set M} (h : T ⊆ S) {x} (a : C S k x) : C T k x := by
  induction k generalizing x with
  | zero => exact a
  | succ k ih => exact fun y hy => ih (a y (h hy))

/-- To check `C S k x`, it suffices to consider the subsets of `S` with at most `k` elements. -/
lemma C.restrict (S : Set M) (x : M)
    (h : ∀ T : Finset M, (T : Set M) ⊆ S → T.card ≤ k → C (T : Set M) k x) : C S k x := by
  classical
  induction k generalizing x with
  | zero => exact h ∅ (by simp) (by simp)
  | succ k ih =>
    intro y hy
    apply ih
    intro T ht hl
    have H := h (insert y T) (by rw [Finset.coe_insert]; exact Set.insert_subset hy ht)
      (le_trans (Finset.card_insert_le _ _) (by omega))
    exact C.weaken (by simp) (H y (by simp))

/-- Let `d` be the bound for `A`, and let `M` satisfy the identities of `A` in `d + 1` variables. If
`(ad y) ^ n` kills the subring `B` of `M` for every `y ∈ B`, then the brackets of `d` elements of
`B` with a further one vanish. -/
lemma C.top_of_gen [Finite A] (hn : 0 < n) (h : Splits A n)
    (e : Bound A d) (r : Rank A M k) (hk : d + 1 ≤ k) (B : LieSubalgebra ℤ M)
    (hb : ∀ y ∈ B, ∀ z ∈ B, adN y n z = 0) : ∀ x ∈ B, C (B : Set M) d x := by
  classical
  intro x hx
  apply C.restrict
  intro T ht hl
  let s := insert x T
  let b : ↥s → M := Subtype.val
  have le : gen b ≤ B := by
    apply gen_le; intro i
    rcases Finset.mem_insert.mp i.property with h | h
    · exact show i.val ∈ B from h.symm ▸ hx
    · exact ht h
  have hs : Nat.card ↥s ≤ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact le_trans (Finset.card_insert_le _ _) (by omega)
  apply C.weaken (S := (gen b : Set M)) (fun y hy => gen_mem b ⟨y, Finset.mem_insert_of_mem hy⟩)
  exact bounded_Engel hn h e (r _ hs) b (fun y hy z hz => hb _ (le hy) _ (le hz)) x
    (gen_mem b ⟨x, by simp [s]⟩)

lemma C.stable {S : Set M} {x y : M} (a : C S k x) (h : ∀ z ∈ S, ⁅z, y⁆ ∈ S) : C S k ⁅y, x⁆ := by
  induction k generalizing x with
  | zero => rw [show x = 0 from a, lie_zero]; rfl
  | succ k ih =>
    intro z hz
    rw [leibniz_lie]
    exact (a _ (h _ hz)).add (ih (a _ hz))

lemma C.power {S : Set M} {x y : M} (a : C S k x) (hy : y ∈ S) : adN y k x = 0 := by
  induction k generalizing x with
  | zero => exact a
  | succ k ih => rw [adN, ← adN_comm]; exact ih (a _ hy)

/-! ### The radical of a subring -/

/-- The subset `I` of `B` contains all brackets of its elements with elements of `B`. -/
def Closed (B : Set M) (I : Set M) : Prop := I ⊆ B ∧ ∀ x ∈ I, ∀ y ∈ B, ⁅x, y⁆ ∈ I

/-- The element `x` lies in a subset `I` of `B` that is closed under brackets with elements of `B`
and such that, for some `t`, the brackets of `t` elements of `I` with an element of `B` vanish. -/
def Rad (B : Set M) (x : M) : Prop :=
  ∃ (I : Set M) (t : ℕ), x ∈ I ∧ Closed B I ∧ ∀ y ∈ B, C I t y

/-- If the brackets of `k` elements of `I` with `x` and the brackets of `d` elements of `J` with `x`
vanish, then so do the brackets of `k + d` differences of an element of `I` and an element of `J`
with `x`. -/
lemma C.merge {B : LieSubalgebra ℤ M} {I J : Set M} (hi : Closed B I) (hj : Closed B J)
    {x : M} (hx : x ∈ B) (a : C I k x) (b : C J d x) :
    C {z | ∃ u ∈ I, ∃ v ∈ J, z = u - v} (k + d) x := by
  induction k generalizing d x with
  | zero => rw [show x = 0 from a]; exact z _ _
  | succ k ih =>
    induction d generalizing x with
    | zero => rw [show x = 0 from b]; exact z _ _
    | succ d il =>
      rintro _ ⟨u, hu, v, hv, rfl⟩
      have h₁ := ih (B.lie_mem (hi.1 hu) hx) (a _ hu) (b.stable (fun t ht => hj.2 t ht u (hi.1 hu)))
      have h₂ := il (B.lie_mem (hj.1 hv) hx) (a.stable (fun t ht => hi.2 t ht v (hj.1 hv))) (b _ hv)
      rw [sub_lie]
      rw [show k + (d + 1) = k + 1 + d by omega] at h₁
      exact h₁.sub h₂

lemma Rad.mem {B : Set M} {x : M} (a : Rad B x) : x ∈ B := by
  obtain ⟨_, _, h, i, _⟩ := a; exact i.1 h

lemma Rad.br {B : Set M} {x y : M} (a : Rad B x) (b : y ∈ B) : Rad B ⁅x, y⁆ := by
  obtain ⟨I, t, h, i, u⟩ := a; exact ⟨I, t, i.2 _ h _ b, i, u⟩

lemma Rad.sub {B : LieSubalgebra ℤ M} {x y : M} (a : Rad B x) (b : Rad B y) : Rad B (x - y) := by
  obtain ⟨I, k, h, i, u⟩ := a
  obtain ⟨J, d, g, j, v⟩ := b
  refine ⟨{z | ∃ x ∈ I, ∃ y ∈ J, z = x - y}, k + d, ⟨_, h, _, g, rfl⟩, ⟨?_, ?_⟩,
    fun z hz => C.merge i j hz (u z hz) (v z hz)⟩
  · rintro _ ⟨_, hx, _, hy, rfl⟩; exact B.sub_mem (i.1 hx) (j.1 hy)
  · rintro _ ⟨_, hx, _, hy, rfl⟩ z hz; exact ⟨_, i.2 _ hx z hz, _, j.2 _ hy z hz, sub_lie _ _ _⟩

lemma Rad.zero (B : LieSubalgebra ℤ M) : Rad B (0 : M) := by
  refine ⟨{0}, 1, rfl, ⟨Set.singleton_subset_iff.mpr B.zero_mem, ?_⟩, ?_⟩
  · rintro x (rfl : x = 0) y _; simp
  · rintro y _ x (rfl : x = 0); simp [C]

/-- The elements with the property `P`, as a Lie subring. -/
def subalg (P : M → Prop) (z : P 0) (s : ∀ {x y}, P x → P y → P (x - y))
    (l : ∀ {x y}, P x → P y → P ⁅x, y⁆) : LieSubalgebra ℤ M :=
  let G : AddSubgroup M := {
    carrier := {x | P x}
    zero_mem' := z
    add_mem' := fun {x y} hx hy => by simpa using s hx (s z hy)
    neg_mem' := fun {x} hx => by simpa using s z hx }
  { carrier := {x | P x}
    zero_mem' := z
    add_mem' := fun hx hy => G.add_mem hx hy
    smul_mem' := fun c _ hx => G.zsmul_mem hx c
    lie_mem' := fun hx hy => l hx hy }

/-- The Lie subring of the elements with the property `Rad B`. -/
def rad (B : LieSubalgebra ℤ M) : LieSubalgebra ℤ M :=
  subalg (Rad B) (Rad.zero _) (fun a b => Rad.sub a b) (fun a b => a.br b.mem)

/-- If `M` satisfies the identities of `A` in `d + 1` variables, then the brackets of `d` elements
of `rad B` with a further one vanish. -/
lemma rad_bound [Finite A] (hn : 0 < n) (h : Splits A n) (hm : Splits M n)
    (e : Bound A d) (r : Rank A M k) (hk : d + 1 ≤ k) (B : LieSubalgebra ℤ M) :
    ∀ x ∈ rad B, C (rad B : Set M) d x := by
  apply C.top_of_gen hn h e r hk
  intro y hy z hz
  obtain ⟨I, t, hy, _, a⟩ := (show Rad B y from hy)
  exact hm.kill hn t ((a z (Rad.mem hz)).power hy)

/-- An element of a smaller subring `D` that lies in the radical of `B` lies in the radical of
`D`. -/
lemma Rad.restrict {B D : LieSubalgebra ℤ M} (hle : D ≤ B) {x : M} (hx : x ∈ D) (a : Rad B x) :
    Rad D x := by
  obtain ⟨I, t, h, i, u⟩ := a
  refine ⟨I ∩ (D : Set M), t, ⟨h, hx⟩, ⟨Set.inter_subset_right, ?_⟩, fun z hz =>
    (u z (hle hz)).weaken Set.inter_subset_left⟩
  exact fun y hy z hz => ⟨i.2 _ hy.1 _ (hle hz), D.lie_mem hy.2 hz⟩

/-- Let `M` satisfy the identities of `A` in `d + 1` variables. If `(ad (ev b w)) ^ n = 0` for all
terms `w` that vanish at `a`, then the values of these terms at `b` lie in the radical of the
subring generated by `b`. -/
lemma kernel_rad [Finite A] (hn : 0 < n) (h : Splits A n) (e : Bound A d)
    (r : Rank A M k) (hk : d + 1 ≤ k) (b : α → M) (a : α → A)
    (ha : ∀ w : W α, ev a w = 0 → ∀ t, adN (ev b w) n t = 0) :
    ∀ w : W α, ev a w = 0 → Rad (gen b) (ev b w) := by
  let I := subalg (M := M) (fun x => ∃ w : W α, ev a w = 0 ∧ ev b w = x)
    ⟨zero, rfl, rfl⟩
    (by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨sub u v, by simp [ev, hu, hv], rfl⟩)
    (by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨br u v, by simp [ev, hu, hv], rfl⟩)
  have cl : Closed (M := M) (gen b) I := by
    constructor
    · rintro _ ⟨u, _, rfl⟩; exact gen_word _ _
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, rfl⟩; exact ⟨br u v, by simp [ev, hu], rfl⟩
  have hi : ∀ y ∈ I, ∀ z ∈ I, adN y n z = 0 := by
    rintro _ ⟨u, hu, rfl⟩ z _; exact ha u hu z
  exact fun w hw => ⟨I, d + 1, ⟨w, hw, rfl⟩, cl, fun y hy z hz =>
    C.top_of_gen hn h e r hk I hi _ (cl.2 _ hz _ hy)⟩

/-! ### A nilpotent ideal with boundedly many cosets -/

/-- The Lie subring generated by a finite set. -/
def G (s : Finset M) : LieSubalgebra ℤ M := gen (fun x : ↥s => x.val)

lemma G.mem {s : Finset M} {x : M} (h : x ∈ s) : x ∈ G s := gen_mem (fun u : ↥s => u.val) ⟨x, h⟩

lemma G.mono {s t : Finset M} (h : s ⊆ t) : G s ≤ G t := gen_le _ (fun i => G.mem (h i.property))

/-- The element `x` lies in the radical of each subring that contains it and has at most `l`
generators. -/
def Near (l : ℕ) (x : M) := ∀ s : Finset M, s.card ≤ l → x ∈ G s → Rad (G s) x

/-- Every tuple `b` of at most `m` elements of `M` has an assignment `a` into `A` such that
`(ad (ev b w)) ^ n = 0` for all terms `w` that vanish at `a`. -/
def CanTest (A M : Type) [LieRing A] [LieRing M] (n m : ℕ) : Prop :=
  ∀ (α : Type) [Finite α], Nat.card α ≤ m → ∀ b : α → M, ∃ a : α → A,
    ∀ w : W α, ev a w = 0 → ∀ t, adN (ev b w) n t = 0

/-- The size of the tuple in `collision`: `q + 1` elements, and `l` more for each pair of them. -/
def big (q l : ℕ) := (q + 1) + ((q + 1) * (q + 1)) * l

/-- If `CanTest` holds for tuples of `big (Nat.card A) l` elements, then among `Nat.card A + 1`
elements of `M` there are two different ones with a difference in `Near l`. -/
lemma collision [Finite A] (hn : 0 < n) (h : Splits A n) (e : Bound A d)
    (r : Rank A M k) (hk : d + 1 ≤ k) {l : ℕ}
    (test : CanTest A M n (big (Nat.card A) l))
    (s : Finset M) (hs : s.card = Nat.card A + 1) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Near l (x - y) := by
  classical
  by_contra! bad
  let D := ↥s × ↥s
  have w (i : D) : ∃ t : Finset M, t.card ≤ l ∧ (i.1.val ≠ i.2.val →
      i.1.val - i.2.val ∈ G t ∧ ¬Rad (G t) (i.1.val - i.2.val)) := by
    by_cases H : i.1.val = i.2.val
    · exact ⟨∅, by simp, by simp [H]⟩
    have hh := bad _ i.1.property _ i.2.property H
    unfold Near at hh; push Not at hh
    obtain ⟨t, a, b, c⟩ := hh; exact ⟨t, a, fun _ => ⟨b, c⟩⟩
  choose t ht wt using w
  let u := s ∪ (Finset.univ.biUnion t)
  have hu : Nat.card ↥u ≤ big (Nat.card A) l := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    apply (Finset.card_union_le _ _).trans
    have H := Finset.card_biUnion_le_card_mul (s := Finset.univ) (f := t) (n := l) (fun i _ => ht i)
    simpa [big, D, hs] using Nat.add_le_add_left H s.card
  let j : ↥s → ↥u := fun x => ⟨x.val, Finset.mem_union_left _ x.property⟩
  obtain ⟨a, ha⟩ := test _ hu Subtype.val
  have no : ¬Function.Injective (a ∘ j) := fun hh => by
    have := Nat.card_le_card_of_injective _ hh
    rw [Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe, hs] at this
    omega
  unfold Function.Injective at no; push Not at no
  obtain ⟨x, y, eq, ne⟩ := no
  have ne' : x.val ≠ y.val := fun he => ne (Subtype.ext he)
  have hy := kernel_rad hn h e r hk _ a ha (sub (var (j x)) (var (j y))) (sub_eq_zero.mpr eq)
  obtain ⟨hd, nb⟩ := wt (x, y) ne'
  have le : t (x, y) ⊆ u := fun v hv => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _, hv⟩)
  exact nb (Rad.restrict (G.mono le) hd hy)

/-- If any `q + 1` elements of `M` include two different ones with a difference in `Near l`, then
some set of at most `q` elements meets every class modulo `Near l`. -/
lemma representatives {l q : ℕ}
    (hc : ∀ s : Finset M, s.card = q + 1 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Near l (x - y)) :
    ∃ R : Finset M, R.card ≤ q ∧ ∀ x : M, ∃ y ∈ R, Near l (x - y) := by
  classical
  let P (s : Finset M) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬Near l (x - y)
  by_contra! h
  have H (m : ℕ) (hm : m ≤ q + 1) : ∃ s : Finset M, s.card = m ∧ P s := by
    induction m with
    | zero => exact ⟨∅, rfl, by simp [P]⟩
    | succ m ih =>
      obtain ⟨s, hs, ps⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := h s (by omega)
      have zn : z ∉ s := fun he => hz z he (by rw [sub_self]; exact fun _ _ _ => Rad.zero _)
      refine ⟨insert z s, by rw [Finset.card_insert_of_notMem zn, hs], ?_⟩
      intro x hx y hy ne
      rcases Finset.mem_insert.mp hx with ex | hx1 <;> rcases Finset.mem_insert.mp hy with ey | hy1
      · exact (ne (ex.trans ey.symm)).elim
      · subst x; exact hz _ hy1
      · subst y; intro na
        apply hz _ hx1
        intro t ht hm
        have H := na t ht (by simpa using (G t).neg_mem hm)
        have H' : z - x ∈ rad (G t) := by simpa using (rad (G t)).neg_mem H
        exact H'
      · exact ps _ hx1 _ hy1 ne
  obtain ⟨s, hs, ps⟩ := H _ le_rfl
  obtain ⟨x, hx, y, hy, ne, b⟩ := hc s hs
  exact ps _ hx _ hy ne b

/-- If the brackets of `k` generators with `x` vanish, then so do those with `⁅y, x⁆`, for every `y`
in the subring that they generate. -/
lemma C.gen_left (b : α → M) {x} (a : C (Set.range b) k x) (y) (hy : y ∈ gen b) :
    C (Set.range b) k ⁅y, x⁆ := by
  obtain ⟨w, rfl⟩ := hy
  induction w generalizing x with
  | zero => simp [ev, C.z]
  | sub _ _ i j => rw [ev, sub_lie]; exact (i a).sub (j a)
  | br _ _ i j => rw [ev, lie_lie]; exact (i (j a)).sub (j (i a))
  | var i =>
    cases k with
    | zero => rw [show x = 0 from a]; exact lie_zero _
    | succ k => exact (a _ ⟨i, rfl⟩).mono (by omega)

/-- If the brackets of `k` generators with `x` vanish, then so do the brackets of `k` elements of
the subring that they generate. -/
lemma C.to_gen (b : α → M) {x} (a : C (Set.range b) k x) : C (gen b : Set M) k x := by
  induction k generalizing x with
  | zero => exact a
  | succ k ih =>
    intro y hy
    apply ih
    obtain ⟨w, rfl⟩ := hy
    induction w with
    | zero => simp [ev, C.z]
    | var i => exact a _ ⟨i, rfl⟩
    | sub _ _ i j => rw [ev, sub_lie]; exact i.sub j
    | br _ _ i j =>
      rw [ev, lie_lie]
      exact (j.gen_left b _ (gen_word _ _)).sub (i.gen_left b _ (gen_word _ _))

/-- If the brackets of `k` generators with a further one vanish, then the same holds for the
elements of the subring that they generate. -/
lemma C.generated (b : α → M) (h : ∀ i, C (Set.range b) k (b i)) :
    ∀ y ∈ gen b, C (gen b : Set M) k y := by
  rintro _ ⟨w, rfl⟩
  apply C.to_gen
  induction w with
  | zero => exact z _ _
  | var i => exact h i
  | sub _ _ i j => exact i.sub j
  | br _ _ _ j => exact j.gen_left _ _ (gen_word _ _)

/-- Every element `x` of the orbit of `Near l` has an element `y` of `M` such that `x` lies in the
radical of each subring with at most `l` generators among which are `y` and the elements of `R`. -/
lemma Orbit.witness {R : Finset M} {l : ℕ} {x : M} (hx : Orbit (R : Set M) {t : M | Near l t} x) :
    ∃ y, ∀ s : Finset M, R ⊆ s → y ∈ s → s.card ≤ l → x ∈ rad (G s) := by
  induction hx with
  | @base x h => exact ⟨x, fun s _ a b => h s b (G.mem a)⟩
  | @step x z a b ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y, fun s hs hm hl => ?_⟩
    rw [← lie_skew]
    exact (rad (G s)).neg_mem (Rad.br (hy s hs hm hl) (G.mem (hs a)))

/-- The brackets of `d` elements of the orbit of `Near l` with a further one vanish, if `l` is at
least `R.card + d + 1`. -/
lemma orbit_bound [Finite A] (hn : 0 < n) (h : Splits A n) (hm : Splits M n)
    (e : Bound A d) (r : Rank A M k) (hk : d + 1 ≤ k) (R : Finset M) (l : ℕ)
    (hl : R.card + d + 1 ≤ l) :
    let S := {x | Orbit (R : Set M) {t : M | Near l t} x}
    ∀ x ∈ S, C S d x := by
  classical
  intro S x hx
  apply C.restrict
  intro T ht hc
  obtain ⟨z, hz⟩ := Orbit.witness hx
  have H (i : ↥T) := Orbit.witness (ht i.property)
  choose y hy using H
  let t := (Finset.univ : Finset ↥T).image y
  let u := insert z (R ∪ t)
  have hu : u.card ≤ l := by
    have h₁ : t.card ≤ T.card := by
      simpa [t] using (Finset.card_image_le (s := Finset.univ) (f := y))
    have h₂ := Finset.card_union_le R t
    have h₃ := Finset.card_insert_le z (R ∪ t)
    unfold u; omega
  have hr : R ⊆ u := fun _ a => Finset.mem_insert_of_mem (Finset.mem_union_left _ a)
  apply C.weaken (S := (rad (G u) : Set M)) _ (rad_bound hn h hm e r hk (G u) x
    (hz u hr (Finset.mem_insert_self _ _) hu))
  intro v hv
  exact hy ⟨v, hv⟩ u hr (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem y (Finset.mem_univ _)))) hu

/-- An ideal `I` of `M` such that the brackets of `d` elements of `I` with a further one vanish, and
a set `R` of at most `q` elements that meets every coset of `I`. -/
structure Cover (M : Type) [LieRing M] (q d : ℕ) where
  R : Finset M
  small : R.card ≤ q
  I : LieSubalgebra ℤ M
  cover : ∀ x : M, ∃ y ∈ R, x - y ∈ I
  stable : ∀ x : M, ∀ y ∈ I, ⁅x, y⁆ ∈ I
  nil : ∀ y ∈ I, C (I : Set M) d y

/-- If `CanTest` holds for tuples of the given size, then `M` has a cover with `q = Nat.card A`. -/
lemma makeCover [Finite A] (hn : 0 < n) (h : Splits A n) (hm : Splits M n)
    (e : Bound A d) (r : Rank A M k) (hk : d + 1 ≤ k)
    (test : CanTest A M n (big (Nat.card A) (Nat.card A + d + 1))) :
    Nonempty (Cover M (Nat.card A) d) := by
  let l := Nat.card A + d + 1
  obtain ⟨R, hs, hr⟩ := representatives (collision hn h e r hk test)
  let S := {x | Orbit (R : Set M) {t : M | Near l t} x}
  let b : ↥S → M := Subtype.val
  have hb : Set.range b = S := Subtype.range_val
  have mem {x} (hx : Orbit (R : Set M) {t : M | Near l t} x) : x ∈ gen b := gen_mem b ⟨x, hx⟩
  refine ⟨R, hs, gen b, ?_, ?_, ?_⟩
  · intro x; obtain ⟨y, hy, he⟩ := hr x; exact ⟨y, hy, mem (.base he)⟩
  · intro x z hz
    obtain ⟨y, hy, he⟩ := hr x
    have H : ⁅y, z⁆ ∈ gen b := by
      obtain ⟨w, rfl⟩ := hz
      induction w with
      | var i => exact mem (.step hy i.property)
      | zero => simp [ev]
      | sub _ _ i j => rw [ev, lie_sub]; exact (gen b).sub_mem i j
      | br _ _ i j =>
        rw [ev, leibniz_lie]
        exact (gen b).add_mem ((gen b).lie_mem i (gen_word b _)) ((gen b).lie_mem (gen_word b _) j)
    simpa only [← add_lie, sub_add_cancel] using
      (gen b).add_mem ((gen b).lie_mem (mem (.base he)) hz) H
  · apply C.generated
    rw [hb]
    exact fun i => orbit_bound hn h hm e r hk R l (by unfold l; omega) _ i.property

/-! ### Identities in the presence of a nilpotent ideal -/

section Degree

variable {q : ℕ} (c : Cover M q d)

/-- The element `x` behaves like one of the `i`-th power of `c.I`: the brackets of `d + 1 - i`
elements of `c.I` with `x` vanish, and if those of `j` elements with `y` vanish, then so do those of
`j - i` elements with `⁅x, y⁆`. -/
def Weight (i : ℕ) (x : M) := C (c.I : Set M) (d + 1 - i) x ∧
  ∀ (j : ℕ) (y : M), C (c.I : Set M) j y → C (c.I : Set M) (j - i) ⁅x, y⁆

/-- Weights add under brackets. -/
lemma wt_br {i j : ℕ} {x y : M} (a : Weight c i x) (b : Weight c j y) :
    Weight c (i + j) ⁅x, y⁆ := by
  constructor
  · rw [Nat.add_comm i j, ← Nat.sub_sub]; exact a.2 _ _ b.1
  intro l z hz
  rw [lie_lie, ← Nat.sub_sub]
  have h₁ := a.2 _ _ (b.2 _ _ hz)
  rw [show l - j - i = l - i - j by omega] at h₁
  exact h₁.sub (b.2 _ _ (a.2 _ _ hz))

/-- Every element has the weight `0`. -/
lemma wt0 (x : M) : Weight c 0 x := by
  simp only [Weight, Nat.sub_zero]
  have h (y : M) (hy : y ∈ c.I) : ⁅y, x⁆ ∈ c.I := by
    rw [← lie_skew]; exact c.I.neg_mem (c.stable _ _ hy)
  exact ⟨fun y hy => c.nil _ (h y hy), fun _ _ a => a.stable h⟩

/-- The elements of `c.I` have the weight `1`. -/
lemma wt1 (x : M) (hx : x ∈ c.I) : Weight c 1 x := by
  refine ⟨c.nil _ hx, ?_⟩
  intro j y hy
  cases j with
  | zero => rw [show y = 0 from hy, lie_zero]; rfl
  | succ j => exact hy x hx

variable [DecidableEq α]

/-- The function of `u` with the value `x` if `s ⊆ u` and `0` otherwise. -/
def mon (s : Finset α) (x : M) (u : Finset α) := if s ⊆ u then x else 0

/-- The functions that are obtained by subtraction from the functions `mon s x` such that `x` has
the weight `s.card`. -/
inductive Mix (c : Cover M q d) : (Finset α → M) → Prop where
  | one (s : Finset α) (x : M) : Weight c s.card x → Mix c (mon s x)
  | sub {f g : Finset α → M} : Mix c f → Mix c g → Mix c (fun u => f u - g u)

/-- Pointwise brackets preserve the class of functions `Mix`. -/
lemma Mix.br {f g : Finset α → M} (a : Mix c f) (b : Mix c g) : Mix c (fun u => ⁅f u, g u⁆) := by
  induction a with
  | sub _ _ i j => simpa only [sub_lie] using Mix.sub i j
  | one s x hx =>
    induction b with
    | sub _ _ i j => simpa only [lie_sub] using Mix.sub i j
    | one t y hy =>
      have e : (fun u => ⁅mon s x u, mon t y u⁆) = mon (s ∪ t) ⁅x, y⁆ := by
        funext u
        simp only [mon, Finset.union_subset_iff]
        split_ifs <;> simp_all
      rw [e]
      have H := wt_br c hx hy
      have L := Finset.card_union_le s t
      exact .one _ _ ⟨H.1.mono (by omega), fun j z hz => (H.2 _ z hz).mono (by omega)⟩

/-- The change of `f` when `i` is removed from its argument. -/
def diffMask (i : α) (f : Finset α → M) (s : Finset α) := f s - f (s.erase i)

/-- A function in the class `Mix` is zero if it vanishes at all sets with at most `d` elements. -/
lemma Mix.vanish {f : Finset α → M} (a : Mix c f) (h : ∀ t, t.card ≤ d → f t = 0)
    (s : Finset α) : f s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card ≤ d
    · exact h s hs
    have H (i) (hi : i ∈ s) : diffMask i f s = f s := by
      rw [diffMask, ih _ (Finset.erase_ssubset hi), sub_zero]
    suffices X : ∀ t : Finset α, t ⊆ s → ∃ D : (Finset α → M) → Finset α → M,
        D f s = f s ∧ (∀ u, u ⊂ s → D f u = 0) ∧
        (∀ g g' u, D (fun v => g v - g' v) u = D g u - D g' u) ∧
        ∀ u x v, D (mon u x) v = if t ⊆ u then mon u x v else 0 by
      obtain ⟨D, hD, hsub, lin, m⟩ := X s le_rfl
      rw [← hD]
      clear ih h H hD X hsub
      induction a with
      | sub _ _ i j => rw [lin, i, j, sub_zero]
      | one t x hx =>
        rw [m]; split
        · rename_i hst
          have := Finset.card_le_card hst
          have hz := hx.1; rw [show d + 1 - t.card = 0 by omega] at hz
          simp [mon, show x = 0 from hz]
        · rfl
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨id, rfl, ih, fun _ _ _ => rfl, by simp⟩
    | @insert i t hi it =>
      intro hts
      obtain ⟨D, hD, subz, lin, m⟩ := it (Finset.insert_subset_iff.mp hts).2
      refine ⟨fun g => diffMask i (D g), ?_, ?_, ?_, ?_⟩
      · simp only [diffMask, hD, subz _ (Finset.erase_ssubset (Finset.insert_subset_iff.mp hts).1),
          sub_zero]
      · intro u hu
        have le : u.erase i ⊂ s := lt_of_le_of_lt (Finset.erase_subset i u) hu
        simp only [diffMask, subz u hu, subz _ le, sub_zero]
      · intro g g' u; simp only [diffMask, lin]; abel
      intro u x v
      simp only [diffMask, m, Finset.insert_subset_iff]
      by_cases hh : i ∈ u
      · have hnu : ¬u ⊆ v.erase i := fun he => (Finset.notMem_erase _ _) (he hh)
        simp [hh, mon, hnu]
      · have e : u ⊆ v.erase i ↔ u ⊆ v := ⟨fun he => he.trans (Finset.erase_subset _ _),
          fun he => Finset.subset_erase.mpr ⟨he, hh⟩⟩
        simp [hh, mon, e]

omit [DecidableEq α] in
/-- The value of a term depends on finitely many variables. -/
lemma W.finite_support (w : W α) : ∃ s : Finset α, ∀ x y : α → M,
    (∀ i ∈ s, x i = y i) → ev x w = ev y w := by
  classical
  induction w with
  | var i => exact ⟨{i}, fun _ _ h => h i (by simp)⟩
  | zero => exact ⟨∅, fun _ _ _ => rfl⟩
  | sub u v a b | br u v a b =>
    obtain ⟨s, hs⟩ := a; obtain ⟨t, ht⟩ := b
    refine ⟨s ∪ t, fun x y h => ?_⟩
    rw [ev, ev, hs x y (fun i hi => h _ (Finset.mem_union_left _ hi)),
      ht x y (fun i hi => h _ (Finset.mem_union_right _ hi))]

omit [DecidableEq α] in
/-- A term that vanishes on `A` vanishes at every assignment into `M` that takes at most `k`
values. -/
lemma Rank.test (r : Rank A M k) (w : W α) (ha : ∀ a : α → A, ev a w = 0) (x : α → M)
    (s : Finset M) (hs : s.card ≤ k) (hx : ∀ i, x i ∈ s) : ev x w = 0 := by
  let j (i) : ↥s := ⟨x i, hx i⟩
  have H := r ↥s (by simpa [Nat.card_eq_fintype_card]) (w.bind (var ∘ j)) zero
    (fun a => by rw [ev_bind]; exact ha _) Subtype.val
  rw [ev_bind] at H; exact H

include c in
omit [DecidableEq α] in
/-- If `M` has a cover and satisfies the identities of `A` in `q + d` variables, then every term
that vanishes on `A` vanishes on `M`. -/
lemma Cover.law (r : Rank A M k) (hk : q + d ≤ k) (w : W α) (ha : ∀ a : α → A, ev a w = 0)
    (x : α → M) : ev x w = 0 := by
  classical
  choose y hy hi using fun i => c.cover (x i)
  let b (s : Finset α) (i : α) := if i ∈ s then x i else y i
  have mix (u : W α) : Mix c (fun s => ev (b s) u) := by
    induction u with
    | zero => convert (Mix.one (α := α) ∅ 0 (wt0 c 0)) using 1; ext; simp [mon, ev]
    | sub _ _ a b => exact .sub a b
    | br _ _ a b => exact Mix.br c a b
    | var i =>
      have hv : y i - x i ∈ c.I := by simpa using c.I.neg_mem (hi i)
      have H := Mix.sub (Mix.one (α := α) ∅ (y i) (wt0 c _)) (Mix.one {i} (y i - x i) (by
        rw [Finset.card_singleton]; exact wt1 c _ hv))
      convert H using 1
      ext s; simp [b, mon, ev]; split <;> simp_all
  obtain ⟨s, hs⟩ := W.finite_support (M := M) w
  rw [hs x (b s) (by intro i h; simp [b, h])]
  apply Mix.vanish c (mix w) _ s
  intro t ht
  apply r.test w ha _ (c.R ∪ t.image x)
  · exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add c.small (Finset.card_image_le.trans ht)).trans hk)
  intro i; unfold b; split
  · rename_i h; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · exact Finset.mem_union_left _ (hy i)

end Degree

/-! ### Finite Lie rings -/

/-- Subrings of `M` satisfy the same identities. -/
lemma Rank.subring (r : Rank A M k) (B : LieSubalgebra ℤ M) : Rank A B k := by
  intro α _ hα u v he b
  apply Subtype.ext
  exact ((W.hom B.incl b u).trans (r α hα u v he (B.incl ∘ b))).trans (W.hom B.incl b v).symm

/-- The idempotence of `(ad y) ^ n` is an identity in two variables, so it passes from `A` to
`M`. -/
lemma Rank.split (r : Rank A M k) (h : Splits A n) (hk : 2 ≤ k) : Splits M n := by
  intro y x
  let b (i : Bool) := if i then x else y
  let w := (var false).iter n (var true)
  have H := r Bool (by simpa [Nat.card_eq_fintype_card]) ((var false).iter n w) w
    (by intro a; simp only [w, ev_iter]; exact h _ _) b
  simpa [w, ev, b] using H

/-- The size of the tuples for which `makeCover` uses `CanTest`. -/
def need (q d : ℕ) := big q (q + d + 1)

/-- A number of variables that suffices for a finite Lie ring with `q` elements and the bound
`d`. -/
def budget (q d : ℕ) := 2 + q + d + (need q d + max 1 (2 * q ^ (need q d)))

lemma room {q : ℕ} (hq : 0 < q) (α : Type) (h : Nat.card α ≤ need q d) :
    Nat.card α + max 1 (2 * q ^ Nat.card α) ≤ budget q d := by
  have := Nat.pow_le_pow_right hq h
  unfold budget; omega

/-- Let `d` be the bound for the finite Lie ring `A`. A term that vanishes on `A` vanishes on every
finite Lie ring `M` that satisfies the identities of `A` in `budget (Nat.card A) d` variables. The
proof is by induction on the order `m` of `M`. -/
lemma finite_law [Finite A] (hn : 0 < n) (h : Splits A n) (e : Bound A d)
    (w : W α) (ha : ∀ a : α → A, ev a w = 0) (m : ℕ) :
    ∀ (M : Type) [LieRing M] [Finite M], Nat.card M = m → Rank A M (budget (Nat.card A) d) →
    ∀ x : α → M, ev x w = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M _ _ hM r x
    have hm := r.split h (by unfold budget; omega)
    by_contra hx
    have crit (y : M) (hy : ∃ t, adN y n t ≠ 0) (b : α → M) : ev (Tagged.cut n y b) w = 0 := by
      let B := gen (Tagged.cut n y b)
      have sm : Nat.card B < m := by
        rw [← hM]
        let := Fintype.ofFinite M
        let := Fintype.ofFinite B
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        apply Fintype.card_lt_of_injective_not_surjective (fun t : B => t.val) Subtype.val_injective
        obtain ⟨t, ht⟩ := hy
        intro H
        obtain ⟨u, rfl⟩ := H t
        exact ht (ker_gen hm hn (b := Tagged.cut n y b)
          (by intro i; simp [Tagged.cut, adN_sub, hm _ _]) _ u.property)
      let z (i) : B := ⟨_, gen_mem (Tagged.cut n y b) i⟩
      have he := ih _ sm B rfl (r.subring B) z
      rw [show Tagged.cut n y b = B.incl ∘ z from rfl, ← W.hom, he, map_zero]
    have test : CanTest A M n (need (Nat.card A) d) := by
      intro β _ hβ b
      apply simultaneous r hn hm w ⟨x, hx⟩ crit _ b
      rw [Nat.card_fun]; exact room Nat.card_pos _ hβ
    obtain ⟨c⟩ := makeCover hn h hm e r (by unfold budget; omega) test
    exact hx (Cover.law c r (by unfold budget; omega) w ha x)

/-- If `M` satisfies the identities of `A` in the finite set `α` of variables, then the values of
`b : α → M` generate a finite subring. -/
lemma finite_gen [Finite A] [Finite α] (r : Models A M α) (b : α → M) : Finite (gen b) := by
  let f (u : W α) : (α → A) → A := fun a => ev a u
  have H (x : gen b) : ∃ u, ev b u = x.val := x.property
  choose u hu using H
  apply Finite.of_injective (fun x => f (u x))
  intro x y e
  exact Subtype.ext ((hu x).symm.trans ((r _ _ (congrFun e) b).trans (hu y)))

/-! ### Finitely generated Lie rings -/

open scoped QuotientGroup

/-- The ideal `I` has finitely many cosets. -/
def Full (I : LieIdeal ℤ M) := ∃ s : Finset M, ∀ x : M, ∃ y ∈ s, x - y ∈ I

/-- `M` is infinite, and each nonzero ideal of `M` has finitely many cosets. -/
def PrimeInf (M : Type) [LieRing M] : Prop := Infinite M ∧
  ∀ I : LieIdeal ℤ M, (∃ x ∈ I, x ≠ (0 : M)) → Full I

/-- An additive subgroup that is stable under all adjoint maps, as an ideal. -/
def idealOf (H : AddSubgroup M) (h : ∀ x : M, ∀ z ∈ H, ⁅x, z⁆ ∈ H) : LieIdeal ℤ M :=
  ⟨{ carrier := H, zero_mem' := H.zero_mem, add_mem' := H.add_mem,
     smul_mem' := fun c _ hz => H.zsmul_mem hz c }, fun hx => h _ _ hx⟩

/-- If `M` satisfies the identities of the finite Lie ring `A` in one variable, then finitely many
elements of `M` generate a finite additive subgroup. -/
lemma finite_sum [Finite A] (r : Rank A M k) (hk : 1 ≤ k) (s : Set M) (hs : s.Finite) :
    (AddSubgroup.closure s : Set M).Finite := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    let b := fun _ : Unit => a
    let B := gen b
    have H := finite_gen (r Unit (by simpa using hk)) b
    have hB : (B : Set M).Finite := Set.toFinite _
    apply ((hB.prod ih).image (fun z => z.1 + z.2)).subset
    intro x hx
    have hle : AddSubgroup.closure (insert a s) ≤
        B.toSubmodule.toAddSubgroup ⊔ AddSubgroup.closure s := by
      rw [AddSubgroup.closure_le]
      exact Set.insert_subset (show a ∈ _ from
        (le_sup_left : B.toSubmodule.toAddSubgroup ≤
            B.toSubmodule.toAddSubgroup ⊔ AddSubgroup.closure s)
          (show a ∈ B.toSubmodule.toAddSubgroup from gen_mem b ()))
        (fun x hx => (le_sup_right : AddSubgroup.closure s ≤
            B.toSubmodule.toAddSubgroup ⊔ AddSubgroup.closure s)
          (AddSubgroup.subset_closure hx))
    obtain ⟨y, hy, z, hz, h⟩ := AddSubgroup.mem_sup.mp (hle hx)
    exact ⟨(y, z), ⟨hy, hz⟩, h⟩

/-- `act x [y₁, y₂, …, yₘ] = ⁅y₁, ⁅y₂, …, ⁅yₘ, x⁆…⁆⁆`. -/
def act (x : M) : List M → M
  | [] => x
  | a :: l => ⁅a, act x l⁆

/-- A permutation of `l` changes `act x l` by an element of `H`, if `H` contains `act x u` for all
lists `u` that are shorter than `l`. -/
lemma act_perm (x : M) {l l' : List M} (p : l.Perm l') (H : AddSubgroup M)
    (h : ∀ u : List M, u.length < l.length → act x u ∈ H) : act x l - act x l' ∈ H := by
  induction p generalizing H with
  | nil => simp
  | @cons a l l' p ih =>
    let K := H.comap (LieAlgebra.ad ℤ M a).toAddMonoidHom
    have Kmem (u : List M) (hu : u.length < l.length) : act x u ∈ K :=
      h (a :: u) (by simpa using hu)
    rw [act, act, ← lie_sub]
    exact ih K Kmem
  | swap a b u =>
    rw [act, act, act, act, ← lie_lie]
    exact h (⁅b, a⁆ :: u) (by simp)
  | trans p q i j =>
    simpa only [sub_add_sub_cancel] using H.add_mem (i H h) (j H (by rw [← p.length_eq]; exact h))

lemma act_rep (x y : M) (l : List M) (j : ℕ) :
    act x (List.replicate j y ++ l) = adN y j (act x l) := by
  induction j <;> simp [List.replicate_succ, act, adN, *]

omit [LieRing M] in
/-- Some element occurs at least `n + n` times in a list of more than `R.card * (n + n)` elements of
`R`. -/
lemma many {R : Finset M} (l : List M) (h : ∀ a ∈ l, a ∈ R) (hl : R.card * (n + n) < l.length) :
    ∃ a u, l.Perm (List.replicate (n + n) a ++ u) := by
  classical
  have H : ∃ a ∈ R, n + n ≤ l.count a := by
    by_contra! H
    have he : ∑ a ∈ R, l.count a = l.length := by
      simpa using (Multiset.sum_count_eq_card (s := R) (m := (l : Multiset M)) h)
    have hh := Finset.sum_le_card_nsmul R (fun a => l.count a) (n + n) (fun a ha => (H a ha).le)
    simp only [he, smul_eq_mul] at hh; omega
  obtain ⟨a, _, ha⟩ := H
  refine ⟨a, ?_⟩
  suffices aux : ∀ (k : ℕ) (l : List M), k ≤ l.count a → ∃ u, l.Perm (List.replicate k a ++ u) from
    aux _ l ha
  intro k
  induction k with
  | zero => exact fun t _ => ⟨t, by simp⟩
  | succ k ih =>
    intro t ht
    have hm : a ∈ t := List.count_pos_iff.mp (by omega)
    have hp := List.perm_cons_erase hm
    have hc := hp.count_eq a
    rw [List.count_cons_self] at hc
    obtain ⟨u, hu⟩ := ih (t.erase a) (by omega)
    exact ⟨u, by rw [List.replicate_succ, List.cons_append]; exact hp.trans (hu.cons a)⟩

/-- A Lie ring is finite if it has a finite ideal with finitely many cosets. -/
lemma Full.finite {I : LieIdeal ℤ M} (hi : Full I) (h : (I : Set M).Finite) : Finite M := by
  obtain ⟨s, hs⟩ := hi
  have H : (Set.univ : Set M).Finite := by
    apply (s.finite_toSet.image2 (fun x y => x + y) h).subset
    intro x _; obtain ⟨y, hy, hi⟩ := hs x
    exact ⟨y, hy, x - y, hi, add_sub_cancel _ _⟩
  exact Set.finite_univ_iff.mp H

/-- If `I` is abelian and has finitely many cosets, then the brackets of at most `m` elements of `M`
with `x ∈ I` take finitely many values. -/
lemma finite_actions (I : LieIdeal ℤ M) (hi : Full I) (ab : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0)
    (x : M) (hx : x ∈ I) (m : ℕ) : {z | ∃ l : List M, l.length ≤ m ∧ act x l = z}.Finite := by
  obtain ⟨s, hs⟩ := hi
  have inside (l : List M) : act x l ∈ I := by
    induction l with
    | nil => exact hx
    | cons _ _ ih => exact I.lie_mem ih
  induction m with
  | zero => simp
  | succ m ih =>
    apply ((Set.finite_singleton x).union (s.finite_toSet.image2 (fun y z => ⁅y, z⁆) ih)).subset
    rintro _ ⟨_ | ⟨a, l⟩, hl, rfl⟩
    · exact .inl rfl
    · obtain ⟨b, hb, h⟩ := hs a
      refine .inr ⟨b, hb, act x l, ⟨l, by simpa using hl, rfl⟩, ?_⟩
      have e := ab _ h _ (inside l)
      rw [sub_lie] at e; exact (sub_eq_zero.mp e).symm

/-- Let `M` be as in `PrimeInf`, let every `(ad y) ^ n` on `M` be idempotent, and let `M` satisfy
the identities of the finite Lie ring `A` in one variable. Then no nonzero ideal of `M` is
abelian. -/
lemma prime_nonabelian [Finite A] (p : PrimeInf M) (r : Rank A M k) (hk : 1 ≤ k)
    (hn : 0 < n) (h : Splits M n) (I : LieIdeal ℤ M) (ne : ∃ x ∈ I, x ≠ (0 : M)) :
    ∃ x ∈ I, ∃ y ∈ I, ⁅x, y⁆ ≠ 0 := by
  classical
  by_contra! ab
  have hi := p.2 I ne
  obtain ⟨x, hx, nx⟩ := ne
  have inside (l : List M) : act x l ∈ I := by
    induction l with
    | nil => exact hx
    | cons _ _ ih => exact I.lie_mem ih
  obtain ⟨R, hr⟩ := hi
  have rep (l : List M) :
      ∃ t : List M, (∀ a ∈ t, a ∈ R) ∧ t.length = l.length ∧ act x t = act x l := by
    induction l with
    | nil => exact ⟨[], by simp⟩
    | cons a l ih =>
      obtain ⟨t, ht, hl, he⟩ := ih
      obtain ⟨y, hy, ha⟩ := hr a
      refine ⟨y :: t, by simpa [hy] using ht, by simp [hl], ?_⟩
      rw [act, he, act, eq_comm, ← sub_eq_zero, ← sub_lie]; exact ab _ ha _ (inside l)
  let m := R.card * (n + n)
  let S := {z | ∃ l : List M, l.length ≤ m ∧ act x l = z}
  let H := AddSubgroup.closure S
  have all (l : List M) : act x l ∈ H := by
    induction l using (measure (List.length (α := M))).wf.induction with
    | h l ih =>
      by_cases sm : l.length ≤ m
      · exact AddSubgroup.subset_closure ⟨l, sm, rfl⟩
      obtain ⟨t, ht, hl, he⟩ := rep l
      obtain ⟨a, u, hu⟩ := many (n := n) t ht (by rw [hl]; exact not_le.mp sm)
      have hlen := hu.length_eq
      simp only [List.length_append, List.length_replicate] at hlen
      have hh := act_perm x hu H (fun v hv => ih v (show v.length < l.length by omega))
      have short : act x (List.replicate n a ++ u) ∈ H :=
        ih _ (show (List.replicate n a ++ u).length < l.length by simp; omega)
      rw [act_rep] at short
      rw [he, act_rep, adN_iter, h] at hh
      simpa using H.add_mem hh short
  have stable (y : M) (z : M) (hz : z ∈ H) : ⁅y, z⁆ ∈ H := by
    induction hz using AddSubgroup.closure_induction with
    | mem t ht => obtain ⟨l, _, rfl⟩ := ht; exact all (y :: l)
    | zero => simp
    | add _ _ _ _ i j => rw [lie_add]; exact H.add_mem i j
    | neg _ _ i => rw [lie_neg]; exact H.neg_mem i
  have F := p.2 (idealOf H stable) ⟨x, all [], nx⟩
  have fi := F.finite (finite_sum r hk S (finite_actions I ⟨R, hr⟩ ab x hx m))
  exact p.1.false

/-- In a Lie ring as in `PrimeInf` two nonzero ideals have a nonzero element in common. -/
lemma prime_meet (p : PrimeInf M) {I J : LieIdeal ℤ M}
    (a : ∃ x ∈ I, x ≠ (0 : M)) (b : ∃ x ∈ J, x ≠ (0 : M)) :
    ∃ x ∈ I ⊓ J, x ≠ (0 : M) := by
  classical
  by_contra! no
  obtain ⟨s, hs⟩ := p.2 J b
  choose y hy hz using hs
  have ff : Finite I := by
    apply Finite.of_injective (fun x : I => (⟨y x, hy x⟩ : ↥s))
    intro x z e
    have he : y x = y z := congrArg Subtype.val e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply no
    refine ⟨I.sub_mem x.property z.property, ?_⟩
    have h' := J.sub_mem (hz x) (hz z)
    rwa [he, sub_sub_sub_cancel_right] at h'
  have fi := (p.2 I a).finite (Set.toFinite _)
  exact p.1.false

/-- The elements with the property `P`, as an ideal. -/
def idealPred (P : M → Prop) (z : P 0) (s : ∀ {x y}, P x → P y → P (x - y))
    (h : ∀ (x y : M), P y → P ⁅x, y⁆) : LieIdeal ℤ M :=
  idealOf { carrier := {x | P x}, zero_mem' := z,
            add_mem' := fun hx hy => by simpa using s hx (s z hy),
            neg_mem' := fun hx => by simpa using s z hx } h

section JustInfinite

variable [Finite A] (piM : PrimeInf M) (r : Rank A M k) (hk : 1 ≤ k)
    (hn : 0 < n) (hm : Splits M n)
include piM r hk hn hm

/-- Under the hypotheses of `prime_nonabelian` every finite set of tests `p i` with
`(ad (p i)) ^ n ≠ 0` marks a nonzero element. -/
lemma prime_marks {ι : Type} [DecidableEq ι] (p : ι → M) (hp : ∀ i, ∃ x, adN (p i) n x ≠ 0)
    (s : Finset ι) : ∃ x, Mark n p s x ∧ x ≠ 0 := by
  let J (u : Finset ι) := idealPred (Mark n p u) (.zero _) (fun a b => .sub a b)
    (fun x _ a => Mark.adv a hm x)
  induction s using Finset.induction_on with
  | empty =>
    have := piM.1
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact ⟨x, .triv _, hx⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := hp i
    have ha : ∃ z ∈ J {i}, z ≠ (0 : M) := ⟨_, Mark.single i x, hx⟩
    have hb : ∃ z ∈ J s, z ≠ (0 : M) := ih
    obtain ⟨a, ha, b, hb, ne⟩ := prime_nonabelian piM r hk hn hm _ (prime_meet piM ha hb)
    have am : Mark n p {i} a := ha.1
    have bm : Mark n p s b := hb.2
    have H := Mark.merge hm (Finset.disjoint_singleton_left.mpr hi) am bm
    rw [Finset.singleton_union] at H
    exact ⟨_, H, ne⟩

/-- Under the hypotheses of `prime_nonabelian` the property `CanTest` holds for tuples that are
small compared with `k`. -/
lemma prime_test (m : ℕ) (size : ∀ α : Type, ∀ [Finite α], Nat.card α ≤ m →
    Nat.card α + max 1 (2 * Nat.card (α → A)) ≤ k) : CanTest A M n m := by
  classical
  intro α _ hα b
  by_contra! bad
  choose w hw t ht using bad
  let := Fintype.ofFinite (α → A)
  obtain ⟨x, hx, ne⟩ :=
    prime_marks piM r hk hn hm (fun i => ev b (w i)) (fun i => ⟨_, ht i⟩) Finset.univ
  exact ne (hx.vanish r hn w b (fun _ => rfl) (by
    simpa [Nat.card_eq_fintype_card] using size α hα) (fun i => ⟨i, Finset.mem_univ _, hw i⟩))

/-- Under the hypotheses of `prime_nonabelian` there is no cover of `M`. -/
lemma prime_no_cover {q : ℕ} (c : Cover M q d) : False := by
  let P (x : M) := x ∈ c.I ∧ ∀ y ∈ c.I, ⁅y, x⁆ = 0
  have stable (x y : M) (a : P y) : P ⁅x, y⁆ := by
    refine ⟨c.stable _ _ a.1, fun z hz => ?_⟩
    rw [leibniz_lie, a.2 z hz, lie_zero, add_zero]
    exact a.2 _ (by rw [← lie_skew]; exact c.I.neg_mem (c.stable _ _ hz))
  let J := idealPred P ⟨c.I.zero_mem, fun _ _ => lie_zero _⟩
    (fun a b => ⟨c.I.sub_mem a.1 b.1, fun y hy => by
      rw [lie_sub, a.2 _ hy, b.2 _ hy, sub_zero]⟩) stable
  have no (x : M) (hx : P x) : x = 0 := by
    by_contra ne
    obtain ⟨a, ha, b, hb, h⟩ := prime_nonabelian piM r hk hn hm J ⟨x, hx, ne⟩
    exact h ((show P b from hb).2 a (show P a from ha).1)
  have kill (j : ℕ) (x : M) (hx : x ∈ c.I) (a : C (c.I : Set M) j x) : x = 0 := by
    induction j generalizing x with
    | zero => exact a
    | succ j ih => exact no _ ⟨hx, fun y hy => ih _ (c.stable _ _ hx) (a y hy)⟩
  have hu : (Set.univ : Set M) ⊆ (c.R : Set M) := by
    intro x _
    obtain ⟨y, hy, he⟩ := c.cover x
    rw [sub_eq_zero.mp (kill _ _ he (c.nil _ he))]; exact hy
  have := Set.finite_univ_iff.mp (c.R.finite_toSet.subset hu)
  exact piM.1.false

end JustInfinite

/-- Let `d` be the bound for the finite Lie ring `A`. A Lie ring as in `PrimeInf` does not satisfy
the identities of `A` in `budget (Nat.card A) d` variables. -/
lemma no_prime [Finite A] (hn : 0 < n) (h : Splits A n) (e : Bound A d)
    (r : Rank A M (budget (Nat.card A) d)) (p : PrimeInf M) : False := by
  have hk : 1 ≤ budget (Nat.card A) d := by unfold budget; omega
  have hm := r.split h (by unfold budget; omega)
  have test := prime_test p r hk hn hm (need (Nat.card A) d) (by
    intro α _ hα; rw [Nat.card_fun]; exact room Nat.card_pos _ hα)
  obtain ⟨c⟩ := makeCover hn h hm e r (by unfold budget; omega) test
  exact prime_no_cover p r hk hn hm c

/-- Let `b` generate `M`. An ideal `I` has finitely many cosets if some finite set `s` meets the
cosets of `0`, of the generators, and of the differences and brackets of the elements of `s`. -/
lemma full_of_tables {b : α → M} (hb : ∀ x, x ∈ gen b) (s : Finset M)
    (I : LieIdeal ℤ M) (h₀ : ∃ y ∈ s, 0 - y ∈ I)
    (hg : ∀ i, ∃ y ∈ s, b i - y ∈ I)
    (hs : ∀ u ∈ s, ∀ v ∈ s, ∃ y ∈ s, (u - v) - y ∈ I)
    (hl : ∀ u ∈ s, ∀ v ∈ s, ∃ y ∈ s, ⁅u, v⁆ - y ∈ I) : Full I := by
  refine ⟨s, ?_⟩
  intro x
  obtain ⟨w, rfl⟩ := hb x
  induction w with
  | zero => exact h₀
  | var => exact hg _
  | sub a b' ia ib =>
    obtain ⟨u, hu, eu⟩ := ia
    obtain ⟨v, hv, ev'⟩ := ib
    obtain ⟨z, hz, ez⟩ := hs _ hu _ hv
    refine ⟨z, hz, ?_⟩
    rw [ev, ← sub_add_sub_cancel _ (u - v), sub_sub_sub_comm]
    exact I.add_mem (I.sub_mem eu ev') ez
  | br a b' ia ib =>
    obtain ⟨u, hu, eu⟩ := ia
    obtain ⟨v, hv, ev'⟩ := ib
    obtain ⟨z, hz, ez⟩ := hl _ hu _ hv
    refine ⟨z, hz, ?_⟩
    rw [ev, ← sub_add_sub_cancel _ ⁅u, v⁆, ← sub_add_sub_cancel _ ⁅ev b a, v⁆, ← lie_sub, ← sub_lie]
    apply I.add_mem _ ez
    apply I.add_mem (I.lie_mem ev')
    rw [← lie_skew]; exact I.neg_mem (I.lie_mem eu)

/-- An infinite Lie ring with finitely many generators has an ideal that is maximal among the ideals
with infinitely many cosets. -/
lemma max_small [Finite α] [Infinite M] (b : α → M) (hb : ∀ x, x ∈ gen b) :
    ∃ I : LieIdeal ℤ M, Maximal (fun I => ¬Full I) I := by
  classical
  have empty : ¬Full (⊥ : LieIdeal ℤ M) := by
    intro h
    apply Finite.false (h.finite _)
    exact (Set.finite_singleton 0).subset (fun x hx => show x = 0 from hx)
  suffices aux : ∀ c ⊆ {I : LieIdeal ℤ M | ¬ Full I}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ {I : LieIdeal ℤ M | ¬Full I}, ∀ z ∈ c, z ≤ ub by
    obtain ⟨I, _, hm⟩ := zorn_le_nonempty₀ _ aux ⊥ empty
    exact ⟨I, hm⟩
  intro c hc chain y hy
  let P (x : M) := ∃ I ∈ c, x ∈ (I : LieIdeal ℤ M)
  have hsub {x z} (a : P x) (d : P z) : P (x - z) := by
    obtain ⟨I, hi, hx⟩ := a; obtain ⟨J, hj, hz⟩ := d
    obtain ⟨K, hk, h₁, h₂⟩ := chain.directedOn I hi J hj
    exact ⟨K, hk, K.sub_mem (h₁ hx) (h₂ hz)⟩
  let U := idealPred P ⟨y, hy, y.zero_mem⟩ hsub
    (by rintro x z ⟨I, hI, hz⟩; exact ⟨I, hI, I.lie_mem hz⟩)
  refine ⟨U, ?_, fun z hz _ ha => ⟨z, hz, ha⟩⟩
  rintro ⟨s, hs⟩
  choose f hf hf' using hs
  have H (t : Set M) (ht : t.Finite) : ∃ I ∈ c, ∀ x ∈ t, x - f x ∈ I := by
    induction t, ht using Set.Finite.induction_on with
    | empty => exact ⟨y, hy, by simp⟩
    | @insert a t ha ht ih =>
      obtain ⟨I, hi, hx⟩ := (show P _ from hf' a)
      obtain ⟨J, hj, hz⟩ := ih
      obtain ⟨K, hk, h₁, h₂⟩ := chain.directedOn I hi J hj
      refine ⟨K, hk, ?_⟩
      rintro x (rfl | h)
      · exact h₁ hx
      · exact h₂ (hz x h)
  let T : Set M := s
  have ht : T.Finite := s.finite_toSet
  obtain ⟨I, hI, G⟩ := H _ ((((Set.finite_singleton (0 : M)).union (Set.finite_range b)).union
    (ht.image2 (fun x y => x - y) ht)).union (ht.image2 (fun x y => ⁅x, y⁆) ht))
  apply hc hI
  exact full_of_tables hb s I ⟨_, hf _, G 0 (.inl (.inl (.inl rfl)))⟩
    (fun i => ⟨_, hf _, G _ (.inl (.inl (.inr ⟨i, rfl⟩)))⟩)
    (fun u hu v hv => ⟨_, hf _, G _ (.inl (.inr ⟨u, hu, v, hv, rfl⟩))⟩)
    (fun u hu v hv => ⟨_, hf _, G _ (.inr ⟨u, hu, v, hv, rfl⟩)⟩)

/-- The quotient by such an ideal is a Lie ring as in `PrimeInf`. -/
lemma prime_of_maximal (I : LieIdeal ℤ M) (h : Maximal (fun J => ¬Full J) I) :
    PrimeInf (M ⧸ I) := by
  classical
  constructor
  · rw [← not_finite_iff_infinite]
    intro hfi
    choose f hf using I.surjective_mkQ
    apply h.1
    refine ⟨(Set.finite_range f).toFinset, fun x => ⟨f (I.mkQ x), ?_, ?_⟩⟩
    · exact (Set.Finite.mem_toFinset _).mpr ⟨_, rfl⟩
    · rw [← I.mkQ_eq_zero, map_sub, hf, sub_self]
  intro J hJ
  let K := LieIdeal.comap I.mkQ J
  have F : Full K := by
    by_contra no
    have le : I ≤ K := by
      intro x hx; rw [show K = LieIdeal.comap I.mkQ J from rfl, LieIdeal.mem_comap,
        I.mkQ_eq_zero.mpr hx]; exact J.zero_mem
    have hi : K ≤ I := h.2 no le
    obtain ⟨x, hx, hn⟩ := hJ
    obtain ⟨z, rfl⟩ := I.surjective_mkQ x
    exact hn (I.mkQ_eq_zero.mpr (hi (LieIdeal.mem_comap.mpr hx)))
  obtain ⟨s, hs⟩ := F
  refine ⟨s.image I.mkQ, ?_⟩
  intro x; obtain ⟨t, rfl⟩ := I.surjective_mkQ x
  obtain ⟨z, hz, he⟩ := hs t
  exact ⟨_, Finset.mem_image_of_mem I.mkQ hz, by rw [← map_sub]; exact LieIdeal.mem_comap.mp he⟩

/-- Quotients of `M` satisfy the same identities. -/
lemma Rank.quotient (r : Rank A M k) (I : LieIdeal ℤ M) : Rank A (M ⧸ I) k := by
  intro α _ hα u v huv x
  choose y hy using fun i => I.surjective_mkQ (x i)
  have eq : x = I.mkQ ∘ y := funext fun i => (hy i).symm
  rw [eq, ← W.hom, ← W.hom, r _ hα u v huv y]

/-- Let `d` be the bound for the finite Lie ring `A`. If `M` satisfies the identities of `A` in
`budget (Nat.card A) d` variables, then finitely many elements of `M` generate a finite subring. -/
lemma locally_finite [Finite A] (hn : 0 < n) (h : Splits A n) (e : Bound A d)
    (r : Rank A M (budget (Nat.card A) d)) [Finite α] (b : α → M) : Finite (gen b) := by
  let z (i : α) : gen b := ⟨b i, gen_mem _ i⟩
  have hg (x : gen b) : x ∈ gen z := by
    obtain ⟨w, hw⟩ := (show ∃ w, ev b w = x.val from x.property)
    exact ⟨w, Subtype.ext ((W.hom (gen b).incl z w).trans hw)⟩
  by_contra hi
  have := not_finite_iff_infinite.mp hi
  obtain ⟨I, hI⟩ := max_small z hg
  exact no_prime hn h e ((r.subring (gen b)).quotient I) (prime_of_maximal I hI)

/-! ### The theorem -/

/--
The variety generated by a finite Lie ring is finitely based: for every finite Lie ring `L`, some
finite set of identities of `L` implies all identities of `L` in every Lie ring. This gives Kourovka
Problem 2.41(b) a positive answer, as did Bakhturin and Ol'shanskii (1975) (Drensky's survey,
Theorem 4.1). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.41
(A. I. Mal'cev) (not read; unverified); resolution: I. V. L'vov, Algebra and Logic 12 (1973),
156-167; R. L. Kruse, J. Algebra 26 (1973), 298-318; Yu. A. Bakhturin and A. Yu. Ol'shanskii, Math.
USSR-Sb. 25 (1975), 507-523; M. R. Vaughan-Lee, Algebra Universalis 9 (1979), 269-280; P. Perkins,
J. Algebra 11 (1969), 298-314; A. N. Trakhtman, Semigroup Forum 27 (1983), 387-389; survey: V.
Drensky, Finite basis problem for varieties of algebraic systems, arXiv:2602.18805 (2026);
Drensky's survey, Theorem 4.1 (varieties generated by
finite associative rings, Kruse and L'vov, and by finite Lie rings, Bahturin-Ol'shanskii, are
finitely based), Theorem 6.2 (Perkins's six-element semigroup is not finitely based) and Theorem 6.3
(Trahtman: every semigroup with at most 5 elements is finitely based),
https://arxiv.org/abs/2602.18805.
-/
public theorem finiteLieRingVarietyFinitelyBased_holds : finiteLieRingVarietyFinitelyBased := by
  classical
  intro A _ _
  obtain ⟨n, hn, h⟩ := splits_finite A
  obtain ⟨d, e⟩ := uniform_bound A
  apply finite_basis_of_rank A (budget (Nat.card A) d)
  intro M _ hm u v he x
  have r := rank_of_models hm
  let w := sub u v
  have ha (a : ℕ → A) : ev a w = 0 := sub_eq_zero.mpr (he a)
  obtain ⟨s, hs⟩ := W.finite_support (M := M) w
  let b : ↥s → M := fun i => x i
  let B := gen b
  have : Finite B := locally_finite hn h e r b
  let y (i : ℕ) : B := if hi : i ∈ s then ⟨x i, gen_mem b ⟨i, hi⟩⟩ else 0
  have H := finite_law hn h e w ha _ B rfl (r.subring B) y
  apply sub_eq_zero.mp
  change ev x w = 0
  rw [hs x (B.incl ∘ y) (by intro i hi; simp [y, hi]), ← W.hom, H, map_zero]

end MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41Wanted
