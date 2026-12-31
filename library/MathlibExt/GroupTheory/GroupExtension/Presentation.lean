/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.Presentation

/-!
# Presentation of a group extension

Let `1 → N → E → G → 1` be an exact sequence of groups. Presentations of `N` and `G` give a
presentation of `E`. Its generators are those of `N` and a lift of each generator of `G`. Its
relators are those of `N`, one for each relator of `G`, and one for the conjugate of each generator
of `N` by each lift. The given presentations may be infinite. If they are finite, then so is the
new one; hence `E` is finitely presented if `N` and `G` are.
-/

open FreeGroup (map of)

namespace GroupExtension

variable {N E G ι κ : Type*} [Group N] [Group E] [Group G]

private theorem exists_factor {H : Type*} [Group H] (P : Group.Presentation N ι)
    (f : FreeGroup ι →* H) (hf : ∀ r ∈ P.rel, f r = 1) : ∃ g : N →* H, ∀ x, g (P.lift x) = f x :=
  ⟨P.lift.liftOfSurjective P.lift_surjective
    ⟨f, P.ker_lift.trans_le (Subgroup.normalClosure_le_normal hf)⟩,
    P.lift.liftOfRightInverse_comp_apply _ _ _⟩

private theorem exists_word (S : GroupExtension N E G) (P : Group.Presentation N ι) {e : E}
    (he : S.rightHom e = 1) : ∃ x, S.inl (P.lift x) = e := by
  obtain ⟨n, rfl⟩ := S.range_inl_eq_ker_rightHom.ge he
  exact (P.lift_surjective n).imp fun _ => congrArg S.inl

private theorem rightHom_lift (S : GroupExtension N E G) (Q : Group.Presentation G κ) {t : κ → E}
    (ht : ∀ j, S.rightHom (t j) = Q.val j) (y : FreeGroup κ) :
    S.rightHom (FreeGroup.lift t y) = Q.lift y :=
  FreeGroup.lift_unique (S.rightHom.comp (FreeGroup.lift t)) fun j => by simp [ht]

/-- **Presentation of a group extension.** Let $1 \to N \to E \to G \to 1$ be an exact sequence of
groups, and regard $N$ as a subgroup of $E$. Let $N$ be presented on generators $x_i$ and $G$ on
generators $y_j$, and choose for each $j$ an element $t_j \in E$ that maps to $y_j$. If $s$ is a
relator of $G$, then $s(t) \in N$; choose a word $w_s$ with $w_s(x) = s(t)$. Choose also words
$u_{ij}$ with $u_{ij}(x) = t_j x_i t_j^{-1}$. Then $E$ is presented on the generators $x_i$ and
$y_j$, where $y_j$ now stands for $t_j$, by the relators

* $r(x)$ for each relator $r$ of $N$,
* $s(y) w_s(x)^{-1}$ for each relator $s$ of $G$,
* $y_j x_i y_j^{-1} u_{ij}(x)^{-1}$ for all $i$ and $j$.

There may be infinitely many generators and relators. No relators are needed for the conjugates
$t_j^{-1} x_i t_j$.

See also D. L. Johnson, Presentations of Groups, London Mathematical Society Student Texts 15,
Cambridge University Press (1997) (not read; unverified). This formalization makes no claim of
independence or priority. -/
public theorem exists_presentation (S : GroupExtension N E G) (P : Group.Presentation N ι)
    (Q : Group.Presentation G κ) (t : κ → E) (ht : ∀ j, S.rightHom (t j) = Q.val j)
    (w : Q.rel → FreeGroup ι) (hw : ∀ s : Q.rel, S.inl (P.lift (w s)) = FreeGroup.lift t s)
    (u : ι → κ → FreeGroup ι)
    (hu : ∀ i j, S.inl (P.lift (u i j)) = t j * S.inl (P.val i) * (t j)⁻¹) :
    ∃ R : Group.Presentation E (ι ⊕ κ), R.val = Sum.elim (S.inl ∘ P.val) t ∧
      R.rel = map Sum.inl '' P.rel ∪
        Set.range (fun s : Q.rel => map Sum.inr s * (map Sum.inl (w s))⁻¹) ∪
        Set.range fun p : ι × κ =>
          of (.inr p.2) * of (.inl p.1) * (of (.inr p.2))⁻¹ * (map Sum.inl (u p.1 p.2))⁻¹ := by
  let A : Set (FreeGroup (ι ⊕ κ)) := map Sum.inl '' P.rel ∪
    Set.range (fun s : Q.rel => map Sum.inr s * (map Sum.inl (w s))⁻¹) ∪
    Set.range fun p : ι × κ =>
      of (.inr p.2) * of (.inl p.1) * (of (.inr p.2))⁻¹ * (map Sum.inl (u p.1 p.2))⁻¹
  let v : ι ⊕ κ → E := Sum.elim (S.inl ∘ P.val) t
  let π : FreeGroup (ι ⊕ κ) →* E := FreeGroup.lift v
  have hl (x : FreeGroup ι) : π (map Sum.inl x) = S.inl (P.lift x) :=
    DFunLike.congr_fun (FreeGroup.ext_hom (π.comp (map Sum.inl)) (S.inl.comp P.lift)
      fun i => by simp [π, v]) x
  have hr (y : FreeGroup κ) : π (map Sum.inr y) = FreeGroup.lift t y :=
    FreeGroup.lift_unique (π.comp (map Sum.inr)) fun j => by simp [π, v]
  have hπ : Function.Surjective π := fun e => by
    obtain ⟨y, hy⟩ := Q.lift_surjective (S.rightHom e)
    obtain ⟨x, hx⟩ := S.exists_word P (e := e * (FreeGroup.lift t y)⁻¹)
      (by rw [map_mul, map_inv, S.rightHom_lift Q ht, hy, mul_inv_cancel])
    exact ⟨map Sum.inl x * map Sum.inr y, by rw [map_mul, hl, hr, hx, inv_mul_cancel_right]⟩
  -- The relators hold in `E`.
  have hA : ∀ r ∈ A, π r = 1 := by
    rintro _ ((⟨r, h, rfl⟩ | ⟨s, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
    · rw [hl, P.lift_rel_eq_one h, map_one]
    · rw [map_mul, map_inv, hl, hr, hw, mul_inv_cancel]
    · rw [map_mul, map_inv, hl, hu]
      simp [π, v]
  let q : FreeGroup (ι ⊕ κ) →* PresentedGroup A := PresentedGroup.mk A
  have hqw (s : Q.rel) : q (map Sum.inr s) = q (map Sum.inl (w s)) :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (.inl (.inr ⟨s, rfl⟩))
  have hqu (i : ι) (j : κ) : q (of (.inr j) * of (.inl i) * (of (.inr j))⁻¹) =
      q (map Sum.inl (u i j)) := PresentedGroup.mk_eq_mk_of_mul_inv_mem (.inr ⟨(i, j), rfl⟩)
  -- `α` maps `N` onto the subgroup that the generators of `N` generate.
  obtain ⟨α, hα⟩ := exists_factor P (q.comp (map Sum.inl)) fun r h =>
    PresentedGroup.one_of_mem (.inl (.inl ⟨r, h, rfl⟩))
  have hαv (i : ι) : α (P.val i) = q (of (.inl i)) := by simpa using hα (of i)
  -- This subgroup is normal: a lift acts on it as an automorphism of `N`.
  have hM : α.range.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
    refine fun z _ => PresentedGroup.generated_by A _ (Sum.rec (fun i => ?_) fun j => ?_) z
    · exact Subgroup.le_normalizer ⟨P.val i, hαv i⟩
    · have h : (MulAut.conj (q (of (.inr j))) : PresentedGroup A →* PresentedGroup A).comp α =
          α.comp (S.conjAct (t j) : N →* N) := P.hom_ext _ _ fun i => by
        have hi : S.conjAct (t j) (P.val i) = P.lift (u i j) :=
          S.inl_injective (by rw [inl_conjAct_comm, hu])
        simpa [hi, hα, hαv] using hqu i j
      change q (of (.inr j)) ∈ _
      rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_range, h, MonoidHom.range_comp,
        MonoidHom.range_eq_top.mpr (S.conjAct (t j)).surjective, ← MonoidHom.range_eq_map]
  -- `β` maps `G` to the quotient by this subgroup.
  obtain ⟨β, hβ⟩ := exists_factor Q ((QuotientGroup.mk' α.range).comp (q.comp (map Sum.inr)))
    fun s h => (QuotientGroup.eq_one_iff _).mpr ⟨_, (hα _).trans (hqw ⟨s, h⟩).symm⟩
  have hβq : (QuotientGroup.mk' α.range).comp q = β.comp (S.rightHom.comp π) := by
    refine FreeGroup.ext_hom _ _ (Sum.rec (fun i => ?_) fun j => ?_)
    · have h : (QuotientGroup.mk (q (of (.inl i))) : PresentedGroup A ⧸ α.range) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨P.val i, hαv i⟩
      simpa [π, v] using h
    · simpa [π, v, ht] using (hβ (of j)).symm
  have hker (x : FreeGroup (ι ⊕ κ)) (hx : π x = 1) : q x = 1 := by
    obtain ⟨n, hn⟩ : q x ∈ α.range := (QuotientGroup.eq_one_iff _).mp
      ((DFunLike.congr_fun hβq x).trans (by simp [hx]))
    obtain ⟨y, rfl⟩ := P.lift_surjective n
    have hy : S.inl (P.lift y) = 1 := (hl y).symm.trans
      ((congrArg (PresentedGroup.toGroup hA) ((hα y).symm.trans hn)).trans hx)
    rw [← hn, S.inl_injective (hy.trans (map_one _).symm), map_one]
  exact ⟨.ofFreeGroupHom π hπ A (le_antisymm
    (fun x hx => PresentedGroup.mk_eq_one_iff.mp (hker x hx))
    (Subgroup.normalClosure_le_normal hA)), funext fun _ => FreeGroup.lift_apply_of, rfl⟩

/-- **Extensions of finitely presented groups are finitely presented.** Let $N$, $E$ and $G$ be
groups with an exact sequence $1 \to N \to E \to G \to 1$. If $N$ and $G$ are finitely presented,
then so is $E$. In particular, a group is finitely presented if it has a finitely presented normal
subgroup with finitely presented quotient.

See also P. Hall, Finiteness conditions for soluble groups, Proc. London Math. Soc. 4 (1954) (not
read; unverified). This formalization makes no claim of independence or priority. -/
public theorem isFinitelyPresented (S : GroupExtension N E G) [hN : Group.IsFinitelyPresented N]
    [hG : Group.IsFinitelyPresented G] : Group.IsFinitelyPresented E := by
  obtain ⟨_, P, hP⟩ := Group.Presentation.isFinitelyPresented_iff_exists_finite_presentation.mp hN
  obtain ⟨_, Q, hQ⟩ := Group.Presentation.isFinitelyPresented_iff_exists_finite_presentation.mp hG
  choose t ht using fun j => S.rightHom_surjective (Q.val j)
  choose w hw using fun s : Q.rel => S.exists_word P (e := FreeGroup.lift t s)
    ((S.rightHom_lift Q ht s).trans (Q.lift_rel_eq_one s.2))
  choose u hu using fun i j => S.exists_word P (e := t j * S.inl (P.val i) * (t j)⁻¹) (by simp)
  obtain ⟨R, -, hR⟩ := S.exists_presentation P Q t ht w hw u hu
  have := hQ.to_subtype
  exact R.isFinitelyPresented
    (hR ▸ ((hP.image _).union (Set.finite_range _)).union (Set.finite_range _))

end GroupExtension
