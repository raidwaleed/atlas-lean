/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.GroupTheory.FreeGroup.Basic
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound
import MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18
import MathlibExt.GroupTheory.WordProblemSolvableShared

/-!
# Deciding fixed points of free group automorphisms

For each rank `r` there is a computable function of the images of the generators, written as words,
whose value is `true` for an automorphism `φ` of the free group of rank `r` if and only if `φ w = w`
for some `w ≠ 1` (`automorphismFixedPointDecidable_holds`).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.25 (G. S.
Makanin). UnsolvedMath record UM-00700640 (`KOU-10.25`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Free groups have finite rank `r`, and an automorphism is given by the images of the free generators
as words (lists of letters with inverse bits). Decidability is a computable function of the
generator images that answers correctly on every input defining an automorphism. The statement asks
for an algorithm for each rank; the algorithm of Bogopolski and Maslakova is uniform in the rank.

Resolution, as credited in the docstring of the theorem: O. Bogopolski and O. Maslakova, Int. J.
Algebra Comput. 26, no. 1 (2016), 29-67. The result is formalized here; the formalization makes no
claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupAutomorphismFixedPointKourovka10Problem25Wanted

/-- **Encoded words in a free group of finite rank.** A word of rank $r$ is a finite list of pairs
$(i, \varepsilon)$ with $i < r$ and $\varepsilon$ a Boolean. It encodes the element of the free
group $F_r$ of rank $r$ that is the product of its letters, where $(i, \mathrm{true})$ stands for
the $i$-th free generator and $(i, \mathrm{false})$ for its inverse. -/
abbrev Word (r : ℕ) : Type :=
  List (Fin r × Bool)

/-- **Endomorphism of a free group given by generator images.** Let $F_r$ be the free group on
generators $e_0, \dots, e_{r-1}$. Given, for each $i < r$, a word $u_i$ in these generators and
their inverses, this is the endomorphism of $F_r$ sending each $e_i$ to the element of $F_r$
represented by $u_i$. -/
def endo {r : ℕ} (img : Fin r → Word r) : FreeGroup (Fin r) →* FreeGroup (Fin r) :=
  FreeGroup.lift fun a => FreeGroup.mk (img a)

/-- **Decidability of fixed points of free group automorphisms (Kourovka 10.25).** The assertion
that for every natural number $r$ there is a computable function $f$ which takes the images of the
$r$ free generators of the free group $F_r$, each encoded as a word in the generators and their
inverses, and returns a Boolean, such that whenever the endomorphism $\varphi$ of $F_r$ sending each
generator to its image is bijective, $f$ returns true exactly when $\varphi(w) = w$ for some
$w \neq 1$ in $F_r$. -/
def automorphismFixedPointDecidable : Prop :=
  ∀ r : ℕ, ∃ f : (Fin r → Word r) → Bool, Computable f ∧
    ∀ img : Fin r → Word r, Function.Bijective (endo img) →
      (f img = true ↔ ∃ w : FreeGroup (Fin r), w ≠ 1 ∧ endo img w = w)

open FreeGroup
open SignedWordSystem (listsUpTo mem_listsUpTo primrec_listsUpTo)
open FixedSubgroupBasisLengthKourovka14Problem23Wanted
  (autNorm fixedSubgroupBasisRecursiveBoundEachRank_holds)
open FreeGroupEquationsDecidableKourovka1Problem18Wanted (Equation)

variable {r : ℕ}

-- The word obtained from `w` by replacing each letter `(i, true)` by `img i` and each letter
-- `(i, false)` by the formal inverse of `img i`. Here `w` is read as an equation without constants.
private def imageWord (img : Fin r → Word r) (w : Word r) : Word r :=
  Equation.subst (w.map fun x => (Sum.inr (x.1 : ℕ), x.2)) (List.ofFn img)

private theorem mk_imageWord (img : Fin r → Word r) (w : Word r) :
    mk (imageWord img w) = endo img (mk w) := by
  rw [imageWord, ← Equation.lift_eq_mk_subst]
  simp [endo, lift_mk, Function.comp_def]

private theorem primrec_imageWord : Primrec₂ (imageWord (r := r)) :=
  (Equation.primrec_subst.comp
    (Primrec.list_map Primrec.snd (Primrec.pair
      (Primrec.sumInr.comp (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂)
    (Primrec.list_ofFn fun i => Primrec.fin_app.comp Primrec.fst (Primrec.const i))).to₂

-- It is primitive recursive whether `w` represents a nontrivial fixed point of `endo img`.
private theorem primrecRel_fixed : PrimrecRel fun (w : Word r) (img : Fin r → Word r) =>
    mk w ≠ 1 ∧ endo img (mk w) = mk w := by
  have hred := MetaMathlibExt.primrec_free_group_reduce (n := r)
  refine PrimrecPred.of_eq ((Primrec.eq.comp (hred.comp Primrec.fst) (Primrec.const [])).not.and
    (Primrec.eq.comp (hred.comp (primrec_imageWord.comp Primrec.snd Primrec.fst))
      (hred.comp Primrec.fst))) fun p => ?_
  beta_reduce
  rw [← mk_imageWord, ne_eq, ← toWord_eq_nil_iff, toWord_mk]
  exact and_congr_right' ⟨reduce.exact, reduce.sound⟩

-- The largest length of the reduced form of a word `img i`, and `0` in rank zero.
private def imageNorm (img : Fin r → Word r) : ℕ :=
  Finset.univ.sup fun i => (reduce (img i)).length

private theorem primrec_imageNorm : Primrec (imageNorm (r := r)) := by
  refine (Primrec.list_foldr (Primrec.list_ofFn fun i => Primrec.list_length.comp
    (MetaMathlibExt.primrec_free_group_reduce.comp (Primrec.fin_app.comp Primrec.id
      (Primrec.const i)))) (Primrec.const 0) (Primrec.nat_max.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun img => ?_
  rw [List.ofFn_eq_map]
  rfl

/--
**Fixed points of free group automorphisms are decidable (Kourovka 10.25).** For every natural
number $r$ there is a computable function $f$ which takes the images of the $r$ free generators of
the free group $F_r$, each encoded as a word in the generators and their inverses, and returns a
Boolean, such that whenever the endomorphism $\varphi$ of $F_r$ sending each generator to its image
is bijective, $f$ returns true exactly when $\varphi(w) = w$ for some $w \neq 1$ in $F_r$.

The Kourovka Archive answers Problem 10.25 "Yes, it does", citing Bogopolski and Maslakova (2016),
who give an algorithm computing a basis of the fixed subgroup of an automorphism of a free group of
finite rank; the automorphism has a non-trivial fixed point exactly when that basis is nonempty.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 10.25 (G. S.
Makanin); resolution: O. Bogopolski and O. Maslakova, Int. J. Algebra Comput. 26, no. 1 (2016),
29-67, algorithm computing a basis of the fixed subgroup of an automorphism of a free group of
finite rank; Kourovka Archive, Problem 10.25 ("Yes, it does").
-/
public theorem automorphismFixedPointDecidable_holds : automorphismFixedPointDecidable := by
  intro r
  obtain ⟨g, hg, hgα⟩ := fixedSubgroupBasisRecursiveBoundEachRank_holds r
  have hsearch : Primrec₂ fun (img : Fin r → Word r) (m : ℕ) => decide
      (∃ w ∈ listsUpTo (Equation.letters r) m, mk w ≠ 1 ∧ endo img (mk w) = mk w) :=
    (primrecRel_fixed.exists_mem_list.comp
      (primrec_listsUpTo.comp (Primrec.const _) Primrec.snd) Primrec.fst).decide
  refine ⟨_, hsearch.to_comp.comp Computable.id (hg.comp primrec_imageNorm.to_comp),
    fun img hb => ?_⟩
  rw [decide_eq_true_iff]
  refine ⟨fun ⟨w, _, hw⟩ => ⟨mk w, hw⟩, fun ⟨w, hw, hfix⟩ => ?_⟩
  obtain ⟨k, b, hbL⟩ := hgα (MulEquiv.ofBijective (endo img) hb)
  -- a homomorphism that is trivial on a basis is trivial, so some basis element is not `1`
  obtain ⟨i, hi⟩ : ∃ i, (b i : FreeGroup (Fin r)) ≠ 1 := by
    by_contra! h
    have h1 := b.ext_hom (MonoidHom.id _) 1 fun i => Subtype.ext (h i)
    exact hw (congrArg Subtype.val (DFunLike.congr_fun h1 ⟨w, hfix⟩))
  refine ⟨(b i : FreeGroup (Fin r)).toWord,
    mem_listsUpTo.2 ⟨?_, fun x _ => Equation.mem_letters x⟩, ?_⟩
  · simpa [imageNorm, autNorm, FreeGroup.norm, endo] using hbL i
  · rw [mk_toWord]
    exact ⟨hi, (b i).2⟩

end MathlibExt.GroupTheory.FreeGroupAutomorphismFixedPointKourovka10Problem25Wanted
