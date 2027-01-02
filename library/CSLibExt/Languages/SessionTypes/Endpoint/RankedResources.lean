/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.SessionTypes.Endpoint.RankedTransport
public import CSLibExt.Languages.SessionTypes.Endpoint.Strengthening

/-!
# Completed ownership transport for ranked typing
-/

@[expose] public section

namespace Cslib.SessionTypes.Endpoint

open PiCalculus

/-- Adding a fresh completed capability preserves every guard inequality
through all seven rules. No active capability can be added by this theorem. -/
theorem RankedType.weaken_completed {n : Nat} {Δ : Context} {p : Proc}
    (h : RankedType n Δ p) {z : Key} {u : Capability} (hz : z ∉ Δ)
    (hu : u.protocol.unfold = .done) (hscope : z.name.ClosedAt n) :
    RankedType n (Δ.insert z u) p := by
  induction h generalizing z u with
  | nil hc hs =>
    exact .nil (hc.insert hu) fun e he =>
      (Finmap.mem_insert.mp he).elim (fun he => he ▸ hscope) (hs e)
  | outName hg hc hs ha hb hp ih =>
    have he := Finmap.mem_of_lookup_eq_some hc
    have hez := ne_of_mem_of_not_mem he hz
    refine .outName (hg.insert_completed hu) ((Finmap.lookup_insert_of_ne _ hez).trans hc)
      hs ha hb ?_
    rw [← Finmap.insert_insert_of_ne _ hez]
    exact ih (Context.fresh_insert_owned hz he) hu hscope
  | inpName hg hc hs ha hp ih =>
    have he := Finmap.mem_of_lookup_eq_some hc
    have hez := ne_of_mem_of_not_mem he hz
    refine .inpName (hg.insert_completed hu) ((Finmap.lookup_insert_of_ne _ hez).trans hc)
      hs ha ?_
    rw [← Finmap.insert_insert_of_ne _ hez, Context.lift_insert]
    exact ih (Context.fresh_lift_of_fresh (Context.fresh_insert_owned hz he)) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope)
  | outEndpoint hg hc hs hd hne ha hb hp ih =>
    have he := Finmap.mem_of_lookup_eq_some hc
    have hez := ne_of_mem_of_not_mem he hz
    have hdz := ne_of_mem_of_not_mem (Finmap.mem_of_lookup_eq_some hd) hz
    refine .outEndpoint (hg.insert_completed hu) ((Finmap.lookup_insert_of_ne _ hez).trans hc)
      hs ((Finmap.lookup_insert_of_ne _ hdz).trans hd) hne ha hb ?_
    rw [Context.erase_insert_ne hdz.symm, ← Finmap.insert_insert_of_ne _ hez]
    exact ih (Context.fresh_insert_owned (fun hm => hz (Finmap.mem_erase.mp hm).2)
      (Finmap.mem_erase.mpr ⟨hne, he⟩)) hu hscope
  | @inpEndpoint n Δ e c r k t s p hg hc hs ha hp ih =>
    have he := Finmap.mem_of_lookup_eq_some hc
    have hez := ne_of_mem_of_not_mem he hz
    refine .inpEndpoint (hg.insert_completed hu) ((Finmap.lookup_insert_of_ne _ hez).trans hc)
      hs ha ?_
    rw [← Finmap.insert_insert_of_ne _ hez, Context.lift_insert,
      ← Finmap.insert_insert_of_ne _ (Key.lift_ne_bound z r).symm]
    exact ih (fun hm => (Finmap.mem_insert.mp hm).elim (Key.lift_ne_bound z r)
      (Context.fresh_lift_of_fresh (Context.fresh_insert_owned hz he))) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope)
  | par hd hp hq ihp ihq =>
    rw [Finmap.insert_union]
    exact .par (Context.disjoint_insert_fresh hd fun hm => hz (Finmap.mem_union.mpr (.inr hm)))
      (ihp (fun hm => hz (Finmap.mem_union.mpr (.inl hm))) hu hscope) hq
  | @nu n Δ c p hp ih =>
    refine .nu (c := c) ?_
    rw [Context.bind_insert]
    exact ih (Context.fresh_bind_of_fresh hz) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope)

/-- Erasing a role can only remove a dependency from a guard check. -/
theorem GuardMin.erase {Δ : Context} {e z : Key} {k : Nat} (h : GuardMin Δ e k) :
    GuardMin (Δ.erase z) e k := by
  intro d c hd ha hde
  have hdz : d ≠ z := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some hd)).1
  rw [Finmap.lookup_erase_ne hdz] at hd
  exact h d c hd ha hde

/-- Actual all-position physical-name absence permits erasure in the
refinement too. Subject and payload lookup obligations are never discarded. -/
theorem RankedType.erase_nameAbsent {n : Nat} {Δ : Context} {p : Proc}
    (h : RankedType n Δ p) {z : Key} (hab : NameAbsent z.name p) :
    RankedType n (Δ.erase z) p := by
  induction h generalizing z with
  | nil hc hs => exact .nil hc.erase fun e he => hs e (Finmap.mem_erase.mp he).2
  | outName hg hc hs ha hb hp ih =>
    obtain ⟨hc', hp'⟩ := erase_outName hc hab.1 (ih hab.2.2)
    exact .outName hg.erase hc' hs ha hb hp'
  | @inpName n Δ e c s p hg hc hs ha hp ih =>
    by_cases hm : z ∈ Δ
    · obtain ⟨hc', hp'⟩ := erase_inpName hc hab.1 hm (ih hab.2)
      exact .inpName hg.erase hc' hs ha hp'
    · rw [Context.erase_of_notMem hm]
      exact .inpName hg hc hs ha hp
  | outEndpoint hg hc hs hd hne ha hb hp ih =>
    have hez : _ ≠ z := fun he => hab.1 (congrArg Key.name he.symm)
    have hdz : _ ≠ z := fun he => hab.2.1 (congrArg Key.name he.symm)
    have ht := ih hab.2.2
    rw [Context.erase_insert_ne hez, Finmap.erase_erase] at ht
    exact .outEndpoint hg.erase ((Finmap.lookup_erase_ne hez).trans hc) hs
      ((Finmap.lookup_erase_ne hdz).trans hd) hne ha hb ht
  | @inpEndpoint n Δ e c r k t s p hg hc hs ha hp ih =>
    by_cases hm : z ∈ Δ
    · obtain ⟨hc', hp'⟩ := erase_inpEndpoint hc hab.1 hm (ih hab.2)
      exact .inpEndpoint hg.erase hc' hs ha hp'
    · rw [Context.erase_of_notMem hm]
      exact .inpEndpoint hg hc hs ha hp
  | par hd hp hq ihp ihq =>
    rw [Context.erase_union]
    exact .par (fun e he ht => hd e (Finmap.mem_erase.mp he).2 (Finmap.mem_erase.mp ht).2)
      (ihp hab.1) (ihq hab.2)
  | @nu n Δ c p hp ih =>
    by_cases hm : z ∈ Δ
    · exact .nu (Context.bind_erase c hm ▸ ih (z := Key.mapName (liftName 0) z) hab)
    · rw [Context.erase_of_notMem hm]
      exact .nu hp

/-- Reattaching a disjoint completed finite context preserves all guards. -/
theorem RankedType.weaken_completed_union {n : Nat} {Δ Θ : Context} {p : Proc}
    (h : RankedType n Δ p) (hd : Finmap.Disjoint Δ Θ) (hc : Θ.Completed)
    (hs : ∀ e ∈ Θ, e.name.ClosedAt n) : RankedType n (Δ ∪ Θ) p := by
  induction Θ using Finmap.induction_on with | _ Θ => ?_
  induction Θ using AList.insertRec with
  | H0 => rwa [Finmap.empty_toFinmap, Finmap.union_empty]
  | IH e c Θ he ih =>
    have he : e ∉ AList.toFinmap Θ := he
    rw [← Finmap.insert_toFinmap] at hd hc hs ⊢
    have hm {x} (hx : x ∈ AList.toFinmap Θ) : x ∈ (AList.toFinmap Θ).insert e c :=
      Finmap.mem_insert.mpr (.inr hx)
    have hem : e ∈ (AList.toFinmap Θ).insert e c := Finmap.mem_insert.mpr (.inl rfl)
    have heD : e ∉ Δ := fun h => hd e h hem
    have hcΘ : Context.Completed (AList.toFinmap Θ) := by
      simpa only [Context.erase_insert_same, Context.erase_of_notMem he] using hc.erase (e := e)
    rw [← Context.insert_union_right_of_fresh heD]
    exact (ih (fun x hx hy => hd x hx (hm hy)) hcΘ fun x hx => hs x (hm hx)).weaken_completed
      (fun h => (Finmap.mem_union.mp h).elim heD he) (hc e c (Finmap.lookup_insert _)) (hs e hem)

end Cslib.SessionTypes.Endpoint
