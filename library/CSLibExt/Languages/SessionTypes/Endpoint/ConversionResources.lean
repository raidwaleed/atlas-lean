/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.SessionTypes.Endpoint.ConversionInversion
public import CSLibExt.Languages.SessionTypes.Endpoint.ContextAlgebra
import CSLibExt.Languages.SessionTypes.Endpoint.EndWeakening
import CSLibExt.Languages.SessionTypes.Endpoint.Strengthening

/-!
# Completed conversion ownership and all-position absence

Seven-rule resource proofs are reconstructed for conversion typing, retaining
actual owned payload capabilities and their semantic advertised comparison.
-/

@[expose] public section

namespace Cslib.SessionTypes.Endpoint.Conversion

open PiCalculus

/-- An unused completed endpoint may be added through every current typing
constructor. Scope and freshness are explicit; active weakening is not admitted. -/
theorem HasType.weaken_completed {n : Nat} {Δ : Context} {p : Proc}
    (h : HasType n Δ p) {z : Key} {u : Capability} (hz : z ∉ Δ)
    (hu : u.protocol.unfold = .done) (hscope : z.name.ClosedAt n) :
    HasType n (Δ.insert z u) p := by
  induction h generalizing z u with
  | nil hc hs => exact HasType.nil_insert (.nil hc hs) hu hscope
  | outName hc hs ha hb hp ih =>
    obtain ⟨hc', hp'⟩ := weaken_outName hc hz
      (ih (Context.fresh_insert_owned hz (Finmap.mem_of_lookup_eq_some hc)) hu hscope)
    exact .outName hc' hs ha hb hp'
  | inpName hc hs ha hp ih =>
    obtain ⟨hc', hp'⟩ := weaken_inpName hc hz (ih (Context.fresh_lift_of_fresh
      (Context.fresh_insert_owned hz (Finmap.mem_of_lookup_eq_some hc))) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope))
    exact .inpName hc' hs ha hp'
  | @outEndpoint n Δ e d c v k t s p hc hs ht hv hne ha hb hp ih =>
    have hez : e ≠ z := fun h => hz (h ▸ Finmap.mem_of_lookup_eq_some hc)
    have hdz : d ≠ z := fun h => hz (h ▸ Finmap.mem_of_lookup_eq_some ht)
    refine .outEndpoint ((Finmap.lookup_insert_of_ne _ hez).trans hc) hs
      ((Finmap.lookup_insert_of_ne _ hdz).trans ht) hv hne ha hb ?_
    rw [Context.erase_insert_ne hdz.symm, ← Finmap.insert_insert_of_ne _ hez]
    exact ih (Context.fresh_insert_owned (fun hm => hz (Finmap.mem_erase.mp hm).2)
      (Finmap.mem_erase.mpr ⟨hne, Finmap.mem_of_lookup_eq_some hc⟩)) hu hscope
  | @inpEndpoint n Δ e c r k t s p hc hs ha hp ih =>
    obtain ⟨hc', hp'⟩ := weaken_inpEndpoint hc hz (ih
      (fun hm => (Finmap.mem_insert.mp hm).elim (Key.lift_ne_bound z r)
        (Context.fresh_lift_of_fresh
          (Context.fresh_insert_owned hz (Finmap.mem_of_lookup_eq_some hc)))) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope))
    exact .inpEndpoint hc' hs ha hp'
  | par hd hp hq ihp ihq =>
    rw [Finmap.insert_union]
    exact .par (Context.disjoint_insert_fresh hd fun hm => hz (Finmap.mem_union.mpr (.inr hm)))
      (ihp (fun hm => hz (Finmap.mem_union.mpr (.inl hm))) hu hscope) hq
  | @nu n Δ c p hp ih =>
    refine .nu (c := c) ?_
    rw [Context.bind_insert]
    exact ih (Context.fresh_bind_of_fresh hz) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope)

/-- A disjoint completed context can be reattached to any typed process,
with the exact finite-map union required by parallel-nil congruence. -/
theorem HasType.weaken_completed_union {n : Nat} {Δ Θ : Context} {p : Proc}
    (h : HasType n Δ p) (hd : Finmap.Disjoint Δ Θ) (hc : Θ.Completed)
    (hs : ∀ e ∈ Θ, e.name.ClosedAt n) : HasType n (Δ ∪ Θ) p := by
  induction Θ using Finmap.induction_on with | _ Θ => ?_
  induction Θ using AList.insertRec with
  | H0 => rwa [Finmap.empty_toFinmap, Finmap.union_empty]
  | IH e c Θ he ih =>
    rw [← Finmap.insert_toFinmap] at hd hc hs ⊢
    change e ∉ Θ.toFinmap at he
    have hdone := hc.erase (e := e)
    rw [Context.erase_insert_same, Context.erase_of_notMem he] at hdone
    have hm {x} (hx : x ∈ Θ.toFinmap) : x ∈ Θ.toFinmap.insert e c :=
      Finmap.mem_insert.mpr (.inr hx)
    have ht := ih (fun x hx hy => hd x hx (hm hy)) hdone (fun x hx => hs x (hm hx))
    have hem : e ∈ Θ.toFinmap.insert e c := Finmap.mem_insert.mpr (.inl rfl)
    have heD : e ∉ Δ := fun h => hd e h hem
    rw [← Context.insert_union_right_of_fresh heD]
    exact ht.weaken_completed (fun h => (Finmap.mem_union.mp h).elim heD he)
      (hc e c (Finmap.lookup_insert _)) (hs e hem)

/-- Removing a parallel nil reattaches exactly its completed ownership;
no active capability is silently dropped. -/
theorem HasType.par_nil_elim {n : Nat} {Δ : Context} {p : Proc}
    (h : HasType n Δ (.par p .nil)) : HasType n Δ p := by
  obtain ⟨Θ, Ξ, rfl, hd, hp, hnil⟩ := h.par_inv
  exact hp.weaken_completed_union hd hnil.nil_inv.1 hnil.nil_inv.2

/-- A role can be erased when its physical name is absent from every
subject, payload and binder-adjusted continuation position of the typed term. -/
theorem HasType.erase_nameAbsent {n : Nat} {Δ : Context} {p : Proc}
    (h : HasType n Δ p) {z : Key} (hab : NameAbsent z.name p) :
    HasType n (Δ.erase z) p := by
  induction h generalizing z with
  | nil hc hs => exact .nil hc.erase fun e he => hs e (Finmap.mem_erase.mp he).2
  | outName hc hs ha hb hp ih =>
    obtain ⟨hc', hp'⟩ := erase_outName hc hab.1 (ih hab.2.2)
    exact .outName hc' hs ha hb hp'
  | @inpName n Δ e c s p hc hs ha hp ih =>
    by_cases hm : z ∈ Δ
    · obtain ⟨hc', hp'⟩ := erase_inpName hc hab.1 hm (ih hab.2)
      exact .inpName hc' hs ha hp'
    · rw [Context.erase_of_notMem hm]
      exact .inpName hc hs ha hp
  | outEndpoint hc hs hd hv hne ha hb hp ih =>
    have hez : _ ≠ z := fun he => hab.1 (congrArg Key.name he.symm)
    have hdz : _ ≠ z := fun he => hab.2.1 (congrArg Key.name he.symm)
    have ht := ih hab.2.2
    rw [Context.erase_insert_ne hez, Finmap.erase_erase] at ht
    exact .outEndpoint ((Finmap.lookup_erase_ne hez).trans hc) hs
      ((Finmap.lookup_erase_ne hdz).trans hd) hv hne ha hb ht
  | @inpEndpoint n Δ e c r k t s p hc hs ha hp ih =>
    by_cases hm : z ∈ Δ
    · obtain ⟨hc', hp'⟩ := erase_inpEndpoint hc hab.1 hm (ih hab.2)
      exact .inpEndpoint hc' hs ha hp'
    · rw [Context.erase_of_notMem hm]
      exact .inpEndpoint hc hs ha hp
  | par hd hp hq ihp ihq =>
    rw [Context.erase_union]
    exact .par (fun e he ht => hd e (Finmap.mem_erase.mp he).2 (Finmap.mem_erase.mp ht).2)
      (ihp hab.1) (ihq hab.2)
  | @nu n Δ c p hp ih =>
    by_cases hm : z ∈ Δ
    · exact .nu (Context.bind_erase c hm ▸ ih (z := Key.mapName (liftName 0) z) hab)
    · rw [Context.erase_of_notMem hm]
      exact .nu hp

/-- An owned capability with no physical-name occurrence must already be
completed. This is derived from typing, including endpoint payload positions. -/
theorem HasType.absent_lookup_completed {n : Nat} {Δ : Context} {p : Proc}
    (h : HasType n Δ p) {z : Key} {t : Capability}
    (hz : Δ.lookup z = some t) (hab : NameAbsent z.name p) :
    t.protocol.unfold = .done := by
  have lookup_after_insert {Θ : Context} {x e : Key} {u v : Capability}
      (hx : Θ.lookup x = some v) (hne : x.name ≠ e.name) :
      (Θ.insert e u).lookup x = some v :=
    (Finmap.lookup_insert_of_ne _ fun h => hne (congrArg Key.name h)).trans hx
  induction h generalizing z t with
  | nil hc hs => exact hc z t hz
  | outName hc hs ha hb hp ih => exact ih (lookup_after_insert hz hab.1) hab.2.2
  | inpName hc hs ha hp ih =>
    exact ih (z := Key.mapName (liftName 0) z)
      (Context.lookup_lift.mpr (lookup_after_insert hz hab.1)) hab.2
  | outEndpoint hc hs hd hv hne ha hb hp ih =>
    exact ih (lookup_after_insert
      ((Finmap.lookup_erase_ne fun h => hab.2.1 (congrArg Key.name h)).trans hz) hab.1) hab.2.2
  | @inpEndpoint n Δ e c r k v s p hc hs ha hp ih =>
    exact ih (z := Key.mapName (liftName 0) z)
      ((Finmap.lookup_insert_of_ne _ (Key.lift_ne_bound z r)).trans
        (Context.lookup_lift.mpr (lookup_after_insert hz hab.1))) hab.2
  | @par n Δ Θ p q hd hp hq ihp ihq =>
    by_cases hm : z ∈ Δ
    · exact ihp ((Finmap.lookup_union_left hm).symm.trans hz) hab.1
    · exact ihq ((Finmap.lookup_union_right hm).symm.trans hz) hab.2
  | nu hp ih =>
    exact ih (z := Key.mapName (liftName 0) z)
      ((Finmap.lookup_insert_of_ne _ (Key.lift_ne_bound z .negative)).trans
        ((Finmap.lookup_insert_of_ne _ (Key.lift_ne_bound z .positive)).trans
          (Context.lookup_lift.mpr hz))) hab


end Cslib.SessionTypes.Endpoint.Conversion
