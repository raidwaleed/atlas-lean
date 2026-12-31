/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.SessionTypes.Endpoint.RuntimeSubstitution

/-!
# Actual completed ambient resources in runtime typing

Completed annotations do not become captured BODY capabilities. Weakening
and erasure use actual unfolded done and all-position physical-name absence.
-/

@[expose] public section

namespace Cslib.SessionTypes.Endpoint.Runtime

open PiCalculus

/-- A completed frame is ignored by shared priority, with NO active-payload exemption. -/
theorem InvocationPriority.insert_completed {sig : ServiceSignature} {Δ : Context}
    (h : InvocationPriority sig Δ) {z : Key} {u : Capability} (hu : u.protocol.unfold = .done) :
    InvocationPriority sig (Δ.insert z u) := by
  intro e c hc ha
  by_cases he : e = z
  · subst e
    cases (Finmap.lookup_insert _).symm.trans hc
    exact (ha hu).elim
  · exact h e c ((Finmap.lookup_insert_of_ne _ he).symm.trans hc) ha

private theorem fresh_owned_ne {Δ : Context} {e z : Key} {c : Capability}
    (hz : z ∉ Δ) (hc : Δ.lookup e = some c) : e ≠ z := by
  intro he
  exact hz (he ▸ Finmap.mem_of_lookup_eq_some hc)

private theorem nonshared_lift {Γ : ServiceEnv} {a : Name}
    (h : ∀ s sig, Γ.lookup s = some sig → a ≠ .const s) :
    ∀ s sig, Γ.lookup s = some sig → liftName 0 a ≠ .const s :=
  fun s sig hs hn => h s sig hs (liftName_injective 0 hn)

/-- ALL10 rules admit a fresh COMPLETED ambient annotation. Its name is scoped
and nonshared; accept/serve BODY ownership is unchanged, never captured. -/
theorem HasType.weaken_completed {n : Nat} {Γ : ServiceEnv} {Δ : Context} {p : Proc}
    (h : HasType n Γ Δ p) {z : Key} {u : Capability} (hz : z ∉ Δ)
    (hu : u.protocol.unfold = .done) (hscope : z.name.ClosedAt n)
    (hshared : ∀ s sig, Γ.lookup s = some sig → z.name ≠ .const s) :
    HasType n Γ (Δ.insert z u) p := by
  have insert_scope {m : Nat} {Θ : Context} {e : Key} {c : Capability}
      (hs : ∀ d ∈ Θ, d.name.ClosedAt m) (he : e.name.ClosedAt m) :
      ∀ d ∈ Θ.insert e c, d.name.ClosedAt m :=
    fun d hd => (Finmap.mem_insert.mp hd).elim (fun h => h ▸ he) (hs d)
  induction h generalizing z u with
  | nil hc hs hsep =>
    exact .nil (hc.insert hu) (insert_scope hs hscope) (hsep.insert z u hshared)
  | outName hg hsep hc hh ha hb hp ih =>
    have hez := fresh_owned_ne hz hc
    refine .outName (hg.insert_completed hu) (hsep.insert z u hshared)
      ((Finmap.lookup_insert_of_ne _ hez).trans hc) hh ha hb ?_
    rw [← Finmap.insert_insert_of_ne _ hez]
    exact ih (Context.fresh_insert_owned hz (Finmap.mem_of_lookup_eq_some hc)) hu hscope hshared
  | inpName hg hsep hc hh ha hp ih =>
    have hez := fresh_owned_ne hz hc
    refine .inpName (hg.insert_completed hu) (hsep.insert z u hshared)
      ((Finmap.lookup_insert_of_ne _ hez).trans hc) hh ha ?_
    rw [← Finmap.insert_insert_of_ne _ hez, Context.lift_insert]
    exact ih (Context.fresh_lift_of_fresh
      (Context.fresh_insert_owned hz (Finmap.mem_of_lookup_eq_some hc))) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope) (nonshared_lift hshared)
  | outEndpoint hg hsep hc hh hd hv hne ha hb hp ih =>
    have hez := fresh_owned_ne hz hc
    have hdz := fresh_owned_ne hz hd
    refine .outEndpoint (hg.insert_completed hu) (hsep.insert z u hshared)
      ((Finmap.lookup_insert_of_ne _ hez).trans hc) hh
      ((Finmap.lookup_insert_of_ne _ hdz).trans hd) hv hne ha hb ?_
    rw [Context.erase_insert_ne hdz.symm, ← Finmap.insert_insert_of_ne _ hez]
    exact ih (Context.fresh_insert_owned (fun hm => hz (Finmap.mem_erase.mp hm).2)
      (Finmap.mem_erase.mpr ⟨hne, Finmap.mem_of_lookup_eq_some hc⟩)) hu hscope hshared
  | @inpEndpoint n Γ Δ e c r k t s p hg hsep hc hh ha hp ih =>
    have hez := fresh_owned_ne hz hc
    refine .inpEndpoint (hg.insert_completed hu) (hsep.insert z u hshared)
      ((Finmap.lookup_insert_of_ne _ hez).trans hc) hh ha ?_
    rw [← Finmap.insert_insert_of_ne _ hez, Context.lift_insert,
      ← Finmap.insert_insert_of_ne _ (Key.lift_ne_bound z r).symm]
    exact ih (fun hm => (Finmap.mem_insert.mp hm).elim (Key.lift_ne_bound z r)
      (Context.fresh_lift_of_fresh
        (Context.fresh_insert_owned hz (Finmap.mem_of_lookup_eq_some hc)))) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope) (nonshared_lift hshared)
  | invoke hs hsep hv hr he hg hb hp ih =>
    have hez := fresh_owned_ne hz hv
    refine .invoke hs (hsep.insert z u hshared) ((Finmap.lookup_insert_of_ne _ hez).trans hv)
      hr he (hg.insert_completed hu) hb ?_
    rw [Context.erase_insert_ne hez.symm]
    exact ih (fun hm => hz (Finmap.mem_erase.mp hm).2) hu hscope hshared
  | accept hs hc hsc hsep hp ih =>
    exact .accept hs (hc.insert hu) (insert_scope hsc hscope) (hsep.insert z u hshared) hp
  | serve ht hp hc hsc hsep ih =>
    exact .serve ht hp (hc.insert hu) (insert_scope hsc hscope) (hsep.insert z u hshared)
  | par hd hp hq ihp ihq =>
    rw [Finmap.insert_union]
    exact .par (Context.disjoint_insert_fresh hd fun hm => hz (Finmap.mem_union.mpr (.inr hm)))
      (ihp (fun hm => hz (Finmap.mem_union.mpr (.inl hm))) hu hscope hshared) hq
  | @nu n Γ Δ c p hs hp ih =>
    refine .nu (c := c) (hs.insert z u hshared) ?_
    rw [Context.bind_insert]
    exact ih (Context.fresh_bind_of_fresh hz) hu
      ((closedAt_liftName_iff _ 0 (Nat.zero_le _) z.name).mpr hscope) (nonshared_lift hshared)

/-- A disjoint completed/scoped/nonshared finite ambient frame can be reattached.
The actual replica/accept BODY is not expanded by those annotations. -/
theorem HasType.weaken_completed_union {n : Nat} {Γ : ServiceEnv} {Δ Θ : Context} {p : Proc}
    (h : HasType n Γ Δ p) (hd : Finmap.Disjoint Δ Θ) (hc : Θ.Completed)
    (hs : ∀ e ∈ Θ, e.name.ClosedAt n) (hsep : Separated Γ Θ) : HasType n Γ (Δ ∪ Θ) p := by
  induction Θ using Finmap.induction_on with | _ Θ => ?_
  induction Θ using AList.insertRec with
  | H0 => rwa [Finmap.empty_toFinmap, Finmap.union_empty]
  | IH e c Θ he ih =>
    rw [← Finmap.insert_toFinmap] at hd hc hs hsep ⊢
    change e ∉ Θ.toFinmap at he
    have hdone := hc.erase (e := e)
    have hsep' := hsep.erase e
    rw [Context.erase_insert_same, Context.erase_of_notMem he] at hdone hsep'
    have hm {x} (hx : x ∈ Θ.toFinmap) : x ∈ Θ.toFinmap.insert e c :=
      Finmap.mem_insert.mpr (.inr hx)
    have ht := ih (fun x hx hy => hd x hx (hm hy)) hdone (fun x hx => hs x (hm hx)) hsep'
    have hem : e ∈ Θ.toFinmap.insert e c := Finmap.mem_insert.mpr (.inl rfl)
    have heD : e ∉ Δ := fun h => hd e h hem
    rw [← Context.insert_union_right_of_fresh heD]
    exact ht.weaken_completed (fun h => (Finmap.mem_union.mp h).elim heD he)
      (hc e c (Finmap.lookup_insert _)) (hs e hem) (hsep e c (Finmap.lookup_insert _))

/-- Removing an owned key preserves the shared priority inequalities on the remainder. -/
theorem InvocationPriority.erase {sig : ServiceSignature} {Δ : Context}
    (h : InvocationPriority sig Δ) (z : Key) : InvocationPriority sig (Δ.erase z) := by
  intro e c hc ha
  by_cases he : e = z
  · subst e
    cases (Finmap.lookup_erase _ _).symm.trans hc
  · exact h e c ((Finmap.lookup_erase_ne he).symm.trans hc) ha

end Cslib.SessionTypes.Endpoint.Runtime
