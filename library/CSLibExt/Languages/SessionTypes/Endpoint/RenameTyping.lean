/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.SessionTypes.Endpoint.TypingTransport

/-!
# Syntax-directed typing transport under collision-free name maps

The transport theorem takes a name map that sends names closed at the source
depth to names closed at the target depth, and whose induced key map is
injective on the owned keys. The proof is by structural induction on typing:
each case reapplies the same rule to the renamed context, and the rule's typing
premises, if any, come from the induction hypotheses.
-/

@[expose] public section

namespace Cslib.SessionTypes.Endpoint

open PiCalculus

/-- Capture-safe rekeying transports all finite-process endpoint typing,
including linear payloads and actual input/ν binders. Collision freedom is
required only on owned keys and can be derived from a delegation split. -/
theorem HasType.rename {n m : Nat} {Δ : Context} {p : Proc} {f : Name → Name}
    (h : HasType n Δ p) (hscope : ∀ a, a.ClosedAt n → (f a).ClosedAt m)
    (hf : Set.InjOn (Key.mapName f) {e | e ∈ Δ}) :
    HasType m (Context.rekey (Key.mapName f) Δ hf) (mapProc f p) := by
  induction h generalizing m f with
  | nil hc hs =>
    refine .nil (hc.rekey hf) fun e he => ?_
    obtain ⟨d, hd, rfl⟩ := Context.mem_rekey.mp he
    exact hscope d.name (hs d hd)
  | @outName n Δ e c b s p hc hs ha hb hp ih =>
    have hi := Context.injOn_insert_owned (c := (⟨c.rank, s⟩ : Capability)) hf
      (Finmap.mem_of_lookup_eq_some hc)
    refine .outName (e := Key.mapName f e) (Context.lookup_rekey.mpr ⟨e, hc, rfl⟩) hs
      (hscope _ ha) (hscope _ hb) ?_
    rw [← Context.rekey_insert hf hi (hi.mono fun _ => Finmap.mem_insert.mpr)]
    exact ih hscope hi
  | @inpName n Δ e c s p hc hs ha hp ih =>
    have hi := Context.injOn_insert_owned (c := (⟨c.rank, s⟩ : Capability)) hf
      (Finmap.mem_of_lookup_eq_some hc)
    have hu := Context.injOn_under_lift hi
    refine .inpName (e := Key.mapName f e) (Context.lookup_rekey.mpr ⟨e, hc, rfl⟩) hs
      (hscope _ ha) ?_
    rw [← Context.rekey_insert hf hi (hi.mono fun _ => Finmap.mem_insert.mpr),
      ← Context.rekey_under_lift hi hu]
    exact ih (fun _ h => under_scoped hscope h) hu
  | @outEndpoint n Δ e d c k t s p hc hs hd hne ha hb hp ih =>
    have hE := Context.injOn_erase hf (e := d)
    have hem := Finmap.mem_of_lookup_eq_some hc
    have hm := Finmap.mem_of_lookup_eq_some hd
    have hi := Context.injOn_insert_owned (c := (⟨c.rank, s⟩ : Capability)) hE
      (Finmap.mem_erase.mpr ⟨hne, hem⟩)
    refine .outEndpoint (e := Key.mapName f e) (d := Key.mapName f d)
      (Context.lookup_rekey.mpr ⟨e, hc, rfl⟩) hs (Context.lookup_rekey.mpr ⟨d, hd, rfl⟩)
      (fun he => hne (hf hem hm he)) (hscope _ ha) (hscope _ hb) ?_
    rw [← Context.rekey_erase hm hf hE,
      ← Context.rekey_insert hE hi (hi.mono fun _ => Finmap.mem_insert.mpr)]
    exact ih hscope hi
  | @inpEndpoint n Δ e c r k t s p hc hs ha hp ih =>
    have hi := Context.injOn_insert_owned (c := (⟨c.rank, s⟩ : Capability)) hf
      (Finmap.mem_of_lookup_eq_some hc)
    have hu := Context.injOn_under_lift hi
    have hR := Context.injOn_under_received hi r (⟨k, t⟩ : Capability)
    refine .inpEndpoint (e := Key.mapName f e) (Context.lookup_rekey.mpr ⟨e, hc, rfl⟩) hs
      (hscope _ ha) ?_
    rw [← Context.rekey_insert hf hi (hi.mono fun _ => Finmap.mem_insert.mpr),
      ← Context.rekey_under_lift hi hu]
    exact Context.rekey_insert hu hR (hR.mono fun _ => Finmap.mem_insert.mpr) ▸
      ih (fun _ h => under_scoped hscope h) hR
  | @par n Δ Θ p q hd hp hq ihp ihq =>
    have hΔ : Set.InjOn (Key.mapName f) {e | e ∈ Δ} :=
      hf.mono fun _ h => Finmap.mem_union.mpr (.inl h)
    have hΘ : Set.InjOn (Key.mapName f) {e | e ∈ Θ} :=
      hf.mono fun _ h => Finmap.mem_union.mpr (.inr h)
    rw [Context.rekey_union hΔ hΘ hf hd]
    exact .par (Context.disjoint_rekey hΔ hΘ (hf.mono fun _ => Finmap.mem_union.mpr) hd)
      (ihp hscope hΔ) (ihq hscope hΘ)
  | @nu n Δ c p hp ih =>
    have hu := Context.injOn_under_bind hf c
    refine .nu (c := c) ?_
    rw [← Context.rekey_bind hf hu]
    exact ih (fun _ h => under_scoped hscope h) hu

/-- Any ambient binder lift transports full endpoint typing without
changing protocols, roles or resource multiplicity. -/
theorem HasType.lift {n : Nat} {Δ : Context} {p : Proc}
    (h : HasType n Δ p) (k : Nat) :
    HasType (n + 1) (Context.lift k Δ) (liftProc k p) := by
  have hf : Set.InjOn (Key.mapName (liftName k)) {e | e ∈ Δ} := by
    intro x _ y _ hxy
    exact Key.mapName_injective (liftName_injective k) hxy
  have ht := h.rename (fun _ ha => ha.lift) hf
  simpa only [Context.lift, mapProc_liftName] using ht

end Cslib.SessionTypes.Endpoint
