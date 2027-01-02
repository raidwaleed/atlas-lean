/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Covering
public import MathlibExt.GroupTheory.FreeBurnside.Canonical.InverseTurns
public import MathlibExt.GroupTheory.FreeBurnside.Canonical.RankOneInduction
import Mathlib.Tactic

/-!
# From one induction step to data of all ranks

`InductionStep n` says that data with the induction hypotheses in all ranks below `r ≥ 2`, whose
roots of rank `r` are the ones of Atkarskaya, Rips and Tent (arXiv:2303.15997v5, Section 4.3), have
a canonical form of rank `r` with the induction hypotheses of rank `r`. From this and rank one, the
recursion gives data with the induction hypotheses in all ranks (`exists_data_all`). Every `n`-th
power lies in the subgroup of some rank, so these data have what the rest of the proof uses
(`exists_data_of_step`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D D' : Data} {n r : ℕ}

/-- The roots of rank `r` as defined in Section 4.3 of the source, from the data of smaller
ranks. -/
private def specRoot (D : Data) (r : ℕ) : Set Word :=
  if r = 1 then rootOne
  else if r = 2 then {x | x ∈ D.Cycl 1 ∧ Primitive x ∧ 1 < x.length ∧
    ∀ a ∈ D.Cycl 0, a ≠ [] → ¬ CyclContains x (wpow a τ)}
  else {x | x ∈ D.Cycl (r - 1) ∧ Primitive x ∧
    ∀ a ∈ D.Cycl 0, Primitive a → CyclContains x (wpow a τ) →
      ∃ j, 1 ≤ j ∧ j ≤ r - 1 ∧ a ∈ D.Root j}

private theorem rootSpec_iff (hr : 1 ≤ r) : D.RootSpec r ↔ D.Root r = D.specRoot r := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    unfold specRoot
    split_ifs with e1 e2
    · subst e1; exact h1 rfl
    · subst e2; exact h2 rfl
    · exact h3 (by omega)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; simpa [specRoot] using h
    · rintro rfl; simpa [specRoot] using h
    · intro h3
      simpa only [specRoot, show ¬ r = 1 by omega, show ¬ r = 2 by omega, ite_false] using h

/- Two data agree up to rank `i`. -/
structure AgreeUpTo (D D' : Data) (i : ℕ) : Prop where
  root : ∀ j ≤ i, D'.Root j = D.Root j
  can : ∀ j ≤ i, D'.can j = D.can j
  Can : ∀ j ≤ i, D'.Can j = D.Can j

private theorem AgreeUpTo.mono {i j : ℕ} (h : D.AgreeUpTo D' i) (hij : j ≤ i) : D.AgreeUpTo D' j :=
  ⟨fun k hk => h.root k (hk.trans hij), fun k hk => h.can k (hk.trans hij),
    fun k hk => h.Can k (hk.trans hij)⟩

private theorem AgreeUpTo.trans {D'' : Data} {i : ℕ} (h : D.AgreeUpTo D' i)
    (h' : D'.AgreeUpTo D'' i) : D.AgreeUpTo D'' i :=
  ⟨fun k hk => (h'.root k hk).trans (h.root k hk), fun k hk => (h'.can k hk).trans (h.can k hk),
    fun k hk => (h'.Can k hk).trans (h.Can k hk)⟩

private theorem AgreeUpTo.N_eq {i j : ℕ} (h : D.AgreeUpTo D' i) (hj : j ≤ i) :
    D'.N n j = D.N n j := by
  refine congrArg Subgroup.normalClosure (Set.ext fun g => ⟨?_, ?_⟩)
  · rintro ⟨k, hk1, hk2, a, ha, rfl⟩
    exact ⟨k, hk1, hk2, a, h.root k (hk2.trans hj) ▸ ha, rfl⟩
  · rintro ⟨k, hk1, hk2, a, ha, rfl⟩
    exact ⟨k, hk1, hk2, a, (h.root k (hk2.trans hj)).symm ▸ ha, rfl⟩

private theorem AgreeUpTo.equiv_iff {i j : ℕ} (h : D.AgreeUpTo D' i) (hj : j ≤ i) {A B : Word} :
    D'.Equiv n j A B ↔ D.Equiv n j A B := by
  unfold Equiv; rw [h.N_eq hj]

private theorem AgreeUpTo.freeModRank_iff {i j α : ℕ} (h : D.AgreeUpTo D' i) (hj : j ≤ i)
    {A : Word} : D'.FreeModRank α j A ↔ D.FreeModRank α j A := by
  constructor
  · intro hA a ha hnot
    exact hA a ha fun k hk1 hk2 hk => hnot k hk1 hk2 (h.root k (hk2.trans hj) ▸ hk)
  · intro hA a ha hnot
    exact hA a ha fun k hk1 hk2 hk => hnot k hk1 hk2 ((h.root k (hk2.trans hj)).symm ▸ hk)

private theorem AgreeUpTo.canTriangle_iff {i j : ℕ} (h : D.AgreeUpTo D' i) (hj : j ≤ i)
    {D₁ D₂ D₃ : Word} : D'.CanTriangle n j D₁ D₂ D₃ ↔ D.CanTriangle n j D₁ D₂ D₃ := by
  unfold CanTriangle
  rw [h.freeModRank_iff hj, h.freeModRank_iff hj, h.freeModRank_iff hj, h.equiv_iff hj]

/- The induction hypotheses of rank `j` only see the data of ranks at most `j`. -/
private theorem AgreeUpTo.IH {i j : ℕ} (h : D.AgreeUpTo D' i) (hj : j ≤ i) (hD : D.IH n j) :
    D'.IH n j := by
  have r1 := h.root j hj
  have c1 := h.can j hj
  have c0 := h.can (j - 1) (by omega)
  have C1 := h.Can j hj
  have C0 := h.Can (j - 1) (by omega)
  have hN := h.N_eq (n := n) hj
  have hroot : ∀ k, k ≤ j → ∀ a, a ∈ D'.Root k ↔ a ∈ D.Root k := fun k hk a => by
    rw [h.root k (hk.trans hj)]
  have hF : ∀ m u, D'.FracPowAbove j m u ↔ D.FracPowAbove j m u := fun m u => by
    unfold FracPowAbove; rw [r1]
  constructor
  case can_eq => rw [c1, c0]; exact hD.can_eq
  case Can_eq => rw [c1, C1, C0]; exact hD.Can_eq
  case Can_subset => rw [C1, C0]; exact hD.Can_subset
  case root_primitive => rw [r1]; exact hD.root_primitive
  case root_rotate => rw [r1]; exact hD.root_rotate
  case root_inv => rw [r1]; exact hD.root_inv
  case root_disjoint =>
    intro k hk
    rw [r1, h.root k (by omega)]; exact hD.root_disjoint k hk
  case immediate =>
    rw [C1, C0]
    exact fun A hA hu => hD.immediate A hA fun u h1 h2 => hu u h1 ((hF _ u).mpr h2)
  case small_cancellation =>
    intro k hk1 hk2 a ha b hb
    exact hD.small_cancellation k hk1 hk2 a ((hroot k hk2 a).mp ha) b ((hroot j le_rfl b).mp hb)
  case idempotent => rw [c1, C1]; exact hD.idempotent
  case can_inv => rw [c1]; exact hD.can_inv
  case equiv_iff => intro A B; rw [h.equiv_iff hj, c1]; exact hD.equiv_iff A B
  case nontrivial => rw [C1, hN]; exact hD.nontrivial
  case triangle =>
    rw [C1, c1]
    intro A hA B hB
    obtain ⟨A', B', X, D₁, D₂, D₃, h1, h2⟩ := hD.triangle A hA B hB
    exact ⟨A', B', X, D₁, D₂, D₃, (h.canTriangle_iff hj).mpr h1, h2⟩
  case periodic =>
    rw [C1]
    intro A L₁ R₁ L₂ R₂ hA hnot
    exact hD.periodic A L₁ R₁ L₂ R₂ hA fun k hk1 hk2 hk => hnot k hk1 hk2 ((hroot k hk2 A).mpr hk)
  case prefix_triangle =>
    rw [C1, c1]
    intro A hA A₁ hA₁
    obtain ⟨A₁', D₁, D₃, h1, h2⟩ := hD.prefix_triangle A hA A₁ hA₁
    exact ⟨A₁', D₁, D₃, (h.canTriangle_iff hj).mpr h1, h2⟩
  case power =>
    rw [c1, hN]; exact hD.power

private theorem AgreeUpTo.cycl_eq {i j : ℕ} (h : D.AgreeUpTo D' i) (hj : j ≤ i) :
    D'.Cycl j = D.Cycl j := by
  unfold Cycl
  rw [h.Can j hj]
  ext A
  refine and_congr_right fun _ => or_congr_right (and_congr_right fun _ => ?_)
  refine exists_congr fun A₁ => exists_congr fun K => and_congr_right fun _ =>
    and_congr_left fun _ => ?_
  exact ⟨fun h1 k hk1 hk2 hk => h1 k hk1 hk2 ((h.root k (hk2.trans hj)).symm ▸ hk),
    fun h1 k hk1 hk2 hk => h1 k hk1 hk2 (h.root k (hk2.trans hj) ▸ hk)⟩

/- The roots of rank `r` of Section 4.3 only depend on the data of ranks below `r`. -/
private theorem AgreeUpTo.specRoot_eq (h : D.AgreeUpTo D' (r - 1)) :
    D'.specRoot r = D.specRoot r := by
  unfold specRoot
  split_ifs with e1 e2
  · rfl
  · rw [h.cycl_eq (by omega), h.cycl_eq (by omega)]
  · rw [h.cycl_eq le_rfl, h.cycl_eq (by omega)]
    ext x
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    refine exists_congr fun k => ⟨?_, ?_⟩
    · rintro ⟨hk1, hk2, hk⟩; exact ⟨hk1, hk2, h.root k hk2 ▸ hk⟩
    · rintro ⟨hk1, hk2, hk⟩; exact ⟨hk1, hk2, (h.root k hk2).symm ▸ hk⟩

private theorem AgreeUpTo.rootSpec {i j : ℕ} (h : D.AgreeUpTo D' i) (hj1 : 1 ≤ j) (hj : j ≤ i)
    (hD : D.RootSpec j) : D'.RootSpec j := by
  rw [rootSpec_iff hj1] at hD ⊢
  rw [h.root j hj, hD, (h.mono (by omega : j - 1 ≤ i)).specRoot_eq]

/- **The induction step.** For all `r ≥ 2` and all data `D` with free reduction in rank `0`, the
induction hypotheses of the ranks from `1` to `r - 1`, the roots of Section 4.3 of the source in the
ranks from `1` to `r`, and `canOne n` as canonical words of rank one, there is a canonical form of
rank `r` with the induction hypotheses of rank `r`. -/
def InductionStep (n : ℕ) : Prop :=
  ∀ (D : Data) (r : ℕ), 2 ≤ r → D.Base → (∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j) →
    (∀ j, 1 ≤ j → j ≤ r → D.RootSpec j) → D.Can 1 = canOne n →
      ∃ f : Word → Word, (D.setCan r f).IH n r

/-- The data `D` with the roots of rank `r` replaced. -/
private def setRoot (D : Data) (r : ℕ) (R : Set Word) : Data where
  Root := Function.update D.Root r R
  can := D.can
  Can := D.Can

private theorem agreeUpTo_setRoot (D : Data) {r i : ℕ} (R : Set Word) (h : i < r) :
    D.AgreeUpTo (D.setRoot r R) i :=
  ⟨fun j hj => Function.update_of_ne (by omega) .., fun _ _ => rfl, fun _ _ => rfl⟩

private theorem agreeUpTo_setCan (D : Data) {r i : ℕ} (f : Word → Word) (h : i < r) :
    D.AgreeUpTo (D.setCan r f) i :=
  ⟨fun _ _ => rfl, fun _ hj => setCan_can_ne D f (by omega),
    fun _ hj => setCan_Can_ne D f (by omega)⟩

/- Data with free reduction in rank `0`, with the induction hypotheses and the roots of Section 4.3
of the source in all ranks from `1` to `r`, and with `canOne n` as canonical words of rank one. -/
structure Good (D : Data) (n r : ℕ) : Prop where
  base : D.Base
  ih : ∀ j, 1 ≤ j → j ≤ r → D.IH n j
  spec : ∀ j, 1 ≤ j → j ≤ r → D.RootSpec j
  can_one : D.Can 1 = canOne n

/- One more rank. -/
private theorem Good.succ (hstep : InductionStep n) (hr : 1 ≤ r) (h : D.Good n r) :
    ∃ D' : Data, D'.Good n (r + 1) ∧ D.AgreeUpTo D' r := by
  set D₁ := D.setRoot (r + 1) (D.specRoot (r + 1)) with hD₁
  have a1 : D.AgreeUpTo D₁ r := agreeUpTo_setRoot D _ (by omega)
  have hb1 : D₁.Base :=
    ⟨h.base.can_zero, h.base.Can_zero, (a1.root 0 (by omega)).trans h.base.Root_zero⟩
  have s1 : ∀ j, 1 ≤ j → j ≤ r + 1 → D₁.RootSpec j := by
    intro j hj1 hj2
    rcases Nat.lt_or_ge j (r + 1) with h1 | h1
    · exact a1.rootSpec hj1 (by omega) (h.spec j hj1 (by omega))
    · obtain rfl : j = r + 1 := by omega
      rw [rootSpec_iff hj1, a1.specRoot_eq (r := r + 1)]
      exact Function.update_self ..
  obtain ⟨f, hf⟩ := hstep D₁ (r + 1) (by omega) hb1
    (fun j hj1 hj2 => a1.IH (by omega) (h.ih j hj1 (by omega))) s1
    (by rw [a1.Can 1 hr]; exact h.can_one)
  have a2 : D₁.AgreeUpTo (D₁.setCan (r + 1) f) r := agreeUpTo_setCan D₁ f (by omega)
  have a3 := a1.trans a2
  refine ⟨D₁.setCan (r + 1) f, ⟨hb1.setCan (by omega) f, ?_, ?_, ?_⟩, a3⟩
  · intro j hj1 hj2
    rcases Nat.lt_or_ge j (r + 1) with h1 | h1
    · exact a3.IH (by omega) (h.ih j hj1 (by omega))
    · obtain rfl : j = r + 1 := by omega
      exact hf
  · intro j hj1 hj2
    rcases Nat.lt_or_ge j (r + 1) with h1 | h1
    · exact a3.rootSpec hj1 (by omega) (h.spec j hj1 (by omega))
    · obtain rfl : j = r + 1 := by omega
      have := s1 (r + 1) (by omega) le_rfl
      rw [rootSpec_iff (by omega)] at this ⊢
      rw [a2.specRoot_eq (r := r + 1), ← this]
      rfl
  · rw [a3.Can 1 hr]; exact h.can_one

/- **Data of all ranks** from the induction step. -/
private theorem exists_data_all (hodd : Odd n) (hstep : InductionStep n) :
    ∃ D : Data, D.Base ∧ D.Can 1 = canOne n ∧ (∀ i, 1 ≤ i → D.IH n i) ∧
      ∀ i, 1 ≤ i → D.RootSpec i := by
  classical
  obtain ⟨D₁, hb, hroot, hCan, -, hIH⟩ := exists_IH_one (n := n) hodd
  have g1 : D₁.Good n 1 := by
    refine ⟨hb, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_, hCan⟩
    · obtain rfl : j = 1 := by omega
      exact hIH
    · obtain rfl : j = 1 := by omega
      exact ⟨fun _ => hroot, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  -- the recursion
  let next : (r : ℕ) → {D : Data // D.Good n (r + 1)} → {D : Data // D.Good n (r + 1 + 1)} :=
    fun r D => ⟨(D.2.succ hstep (by omega)).choose, (D.2.succ hstep (by omega)).choose_spec.1⟩
  let seq : (r : ℕ) → {D : Data // D.Good n (r + 1)} := fun r => Nat.rec ⟨D₁, g1⟩ next r
  have hseq : ∀ r, (seq r).1.AgreeUpTo (seq (r + 1)).1 (r + 1) := fun r =>
    ((seq r).2.succ hstep (by omega)).choose_spec.2
  have hseq' : ∀ r k, r ≤ k → (seq r).1.AgreeUpTo (seq k).1 (r + 1) := by
    intro r k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ k hk ih => exact ih.trans ((hseq k).mono (by omega))
  let D : Data :=
    { Root := fun i => (seq i).1.Root i
      can := fun i => (seq i).1.can i
      Can := fun i => (seq i).1.Can i }
  have hD : ∀ r, (seq r).1.AgreeUpTo D (r + 1) := by
    intro r
    have key : ∀ j ≤ r + 1, (seq j).1.AgreeUpTo (seq r).1 j ∨ (seq r).1.AgreeUpTo (seq j).1 j := by
      intro j hj
      rcases le_total j r with h | h
      · exact Or.inl ((hseq' j r h).mono (by omega))
      · exact Or.inr ((hseq' r j h).mono hj)
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rcases key j hj with h | h
      · exact (h.root j le_rfl).symm
      · exact h.root j le_rfl
    · rcases key j hj with h | h
      · exact (h.can j le_rfl).symm
      · exact h.can j le_rfl
    · rcases key j hj with h | h
      · exact (h.Can j le_rfl).symm
      · exact h.Can j le_rfl
  refine ⟨D, ⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [(hD 0).can 0 (by omega)]; exact hb.can_zero
  · rw [(hD 0).Can 0 (by omega)]; exact hb.Can_zero
  · rw [(hD 0).root 0 (by omega)]; exact hb.Root_zero
  · rw [(hD 0).Can 1 (by omega)]; exact hCan
  · exact (hD i).IH (by omega) ((seq i).2.ih i hi (by omega))
  · exact (hD i).rootSpec hi (by omega) ((seq i).2.spec i hi (by omega))

/- For odd `n ≥ 584` with the induction step `InductionStep n`, there are data `D` with `D.Base`
and `D.IH n 1` whose roots of rank one are the one-letter words and whose canonical words of rank
one are `canOne n`, such that `D.Used n i` holds for all `i ≥ 2` and the `n`-th power of every
element of the free group lies in some `D.N n r`. -/
theorem exists_data_of_step (hn : 584 ≤ n) (hodd : Odd n) (hstep : InductionStep n) :
    ∃ D : Data, D.Base ∧ D.Root 1 = rootOne ∧ D.Can 1 = canOne n ∧ D.IH n 1 ∧
      (∀ i, 2 ≤ i → D.Used n i) ∧ ∀ g : FreeGroup (Fin 2), ∃ r, g ^ n ∈ D.N n r := by
  obtain ⟨D, hb, hCan, hIH, hspec⟩ := exists_data_all hodd hstep
  exact ⟨D, hb, (hspec 1 le_rfl).1 rfl, hCan, hIH 1 le_rfl, fun i hi => (hIH i (by omega)).used,
    exists_pow_mem hb hIH hspec hn⟩

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
