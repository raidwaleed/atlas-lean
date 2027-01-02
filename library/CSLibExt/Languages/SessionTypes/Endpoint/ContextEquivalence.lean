/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.SessionTypes.Endpoint.ConversionTyping
public import CSLibExt.Languages.SessionTypes.Endpoint.ContextAlgebra

/-!
# Pointwise semantic equivalence of actual finite ownership maps

Option.Rel compares matching lookups, so neither missing keys nor changed
capability ranks are equated. Restriction uses the existing multiset filter
with the original finite-map no-duplicate-key invariant.
-/

@[expose] public section

namespace Cslib.SessionTypes.Endpoint

/-- Same lookup domain, identical enclosing capability ranks, and equivalent
protocol trees. No matching split or retyping result is stored. -/
def ContextEquivalent (Δ Ξ : Context) : Prop :=
  ∀ e, Option.Rel Capability.Equivalent (Δ.lookup e) (Ξ.lookup e)

namespace ContextEquivalent

/-- Reflexivity of actual matching lookups. -/
theorem refl (Δ : Context) : ContextEquivalent Δ Δ := by
  intro e
  cases Δ.lookup e with
  | none => exact Option.Rel.none
  | some c => exact Option.Rel.some (Capability.Equivalent.refl c)

/-- Matching source lookup yields an actual target binding and rank/tree relation. -/
theorem lookup {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) {e : Key} {c : Capability}
    (hc : Δ.lookup e = some c) : ∃ d, Ξ.lookup e = some d ∧ c.Equivalent d := by
  have he := h e
  rw [hc] at he
  generalize Ξ.lookup e = b at he ⊢
  cases he with
  | some hr => exact ⟨_, rfl, hr⟩

/-- Symmetry includes both absent and present endpoints. -/
theorem symm {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) : ContextEquivalent Ξ Δ := by
  intro e
  have he := h e
  generalize Δ.lookup e = a, Ξ.lookup e = b at he ⊢
  cases he with
  | none => exact .none
  | some hr => exact .some hr.symm

/-- Transitivity requires the same intermediate lookup, not a chosen representative. -/
theorem trans {Δ Ξ Ω : Context} (h : ContextEquivalent Δ Ξ) (h' : ContextEquivalent Ξ Ω) :
    ContextEquivalent Δ Ω := by
  intro e
  have he := h e
  have he' := h' e
  generalize Δ.lookup e = a, Ξ.lookup e = b, Ω.lookup e = c at he he' ⊢
  cases he with
  | none => exact he'
  | some hr =>
    cases he' with
    | some hr' => exact Option.Rel.some (hr.trans hr')

/-- Exact key-domain invariance. -/
theorem mem_iff {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) (e : Key) : e ∈ Δ ↔ e ∈ Ξ := by
  have half {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) (he : e ∈ Δ) : e ∈ Ξ := by
    obtain ⟨_, hc⟩ := Finmap.mem_iff.mp he
    obtain ⟨_, hd, _⟩ := h.lookup hc
    exact Finmap.mem_of_lookup_eq_some hd
  exact ⟨half h, half h.symm⟩

/-- Completion invariance uses actual unfolded done, not just empty ownership. -/
theorem completed {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) (hc : Δ.Completed) : Ξ.Completed := by
  intro e d hd
  obtain ⟨c, he, hr⟩ := h.symm.lookup hd
  exact hr.2.done_iff.mpr (hc e c he)

/-- Scope of every actual owned key is unchanged with the exact domain. -/
theorem scope {Δ Ξ : Context} {n : Nat} (h : ContextEquivalent Δ Ξ)
    (hs : ∀ e ∈ Δ, e.name.ClosedAt n) : ∀ e ∈ Ξ, e.name.ClosedAt n :=
  fun e he => hs e ((h.mem_iff e).mpr he)

/-- Corresponding insertions preserve literal rank and semantic type equivalence. -/
theorem insert {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) (e : Key) {c d : Capability}
    (hr : c.Equivalent d) : ContextEquivalent (Δ.insert e c) (Ξ.insert e d) := by
  intro x
  by_cases he : x = e
  · subst x
    simpa only [Finmap.lookup_insert] using Option.Rel.some hr
  · simpa only [Finmap.lookup_insert_of_ne _ he] using h x

/-- Both sides erase precisely the same key. -/
theorem erase {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) (e : Key) :
    ContextEquivalent (Δ.erase e) (Ξ.erase e) := by
  intro x
  by_cases he : x = e
  · subst x
    simpa only [Finmap.lookup_erase] using Option.Rel.none
  · simpa only [Finmap.lookup_erase_ne he] using h x

/-- Bidirectional actual lookup correspondence suffices for Option.Rel. -/
theorem of_lookups {Δ Ξ : Context}
    (hf : ∀ e c, Δ.lookup e = some c → ∃ d, Ξ.lookup e = some d ∧ c.Equivalent d)
    (hb : ∀ e d, Ξ.lookup e = some d → ∃ c, Δ.lookup e = some c ∧ c.Equivalent d) :
    ContextEquivalent Δ Ξ := by
  intro e
  cases hc : Δ.lookup e with
  | some c =>
    obtain ⟨d, hd, hr⟩ := hf e c hc
    exact hd ▸ .some hr
  | none =>
    cases hd : Ξ.lookup e with
    | none => exact .none
    | some d =>
      obtain ⟨c, he, -⟩ := hb e d hd
      cases hc.symm.trans he

/-- Left-biased unions respect equivalent key domains on BOTH sides. -/
theorem union {Γ Γ' Θ Θ' : Context} (hΓ : ContextEquivalent Γ Γ')
    (hΘ : ContextEquivalent Θ Θ') : ContextEquivalent (Γ ∪ Θ) (Γ' ∪ Θ') := by
  intro e
  by_cases he : e ∈ Γ
  · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left ((hΓ.mem_iff e).mp he)]
    exact hΓ e
  · have he' : e ∉ Γ' := fun hm => he ((hΓ.mem_iff e).mpr hm)
    rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he']
    exact hΘ e

/-- Canonical binder lift preserves corresponding values and exact domains. -/
theorem lift {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) (k : Nat) :
    ContextEquivalent (Context.lift k Δ) (Context.lift k Ξ) := by
  have half {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) (e c)
      (hc : (Context.lift k Δ).lookup e = some c) :
      ∃ d, (Context.lift k Ξ).lookup e = some d ∧ c.Equivalent d := by
    obtain ⟨a, ha, rfl⟩ := Context.lookup_rekey.mp hc
    obtain ⟨d, hd, hr⟩ := h.lookup ha
    exact ⟨d, Context.lookup_lift.mpr hd, hr⟩
  refine of_lookups (half h) fun e d hd => ?_
  obtain ⟨c, hc, hr⟩ := half h.symm e d hd
  exact ⟨c, hc, hr.symm⟩

/-- A chosen exact dual private pair can be preserved or equivalently changed. -/
theorem bind {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ) {c d : Capability}
    (hr : c.Equivalent d) : ContextEquivalent (Context.bind c Δ) (Context.bind d Ξ) :=
  ((h.lift 0).insert ⟨.var 0, .positive⟩ hr).insert ⟨.var 0, .negative⟩ hr.dual

/-- Semantic compatibility is invariant, including explicit enclosing ranks. -/
theorem compatible {Δ Ξ : Context} (h : ContextEquivalent Δ Ξ)
    (hc : Conversion.Compatible Δ) : Conversion.Compatible Ξ := by
  intro e c d he hp
  obtain ⟨c', he', hr⟩ := h.symm.lookup he
  obtain ⟨d', hp', hs⟩ := h.symm.lookup hp
  exact (hs.trans (hc e c' d' he' hp')).trans hr.dual.symm

end ContextEquivalent

/-- Restrict actual target bindings to the exact key domain of a source map.
The implementation is canonical multiset filtering, not a new finite map. -/
def Context.projectKeys (Γ Ξ : Context) : Context where
  entries := Ξ.entries.filter (fun x => x.1 ∈ Γ)
  nodupKeys := by
    apply Multiset.nodup_keys.mp
    exact Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le _ _))
      Ξ.nodupKeys.nodup_keys

/-- Projection retains precisely the actual target binding at a source key. -/
theorem Context.lookup_projectKeys {Γ Ξ : Context} {e : Key} {c : Capability} :
    (Γ.projectKeys Ξ).lookup e = some c ↔ Ξ.lookup e = some c ∧ e ∈ Γ := by
  simp only [Finmap.lookup_eq_some_iff, projectKeys, Multiset.mem_filter]

/-- The projected domain is the exact intersection of actual owned domains. -/
theorem Context.mem_projectKeys {Γ Ξ : Context} {e : Key} :
    e ∈ Γ.projectKeys Ξ ↔ e ∈ Ξ ∧ e ∈ Γ := by
  simp only [Finmap.mem_iff, Context.lookup_projectKeys, exists_and_right]

/-- Outside a source domain the projection is literally absent. -/
theorem Context.projectKeys_none {Γ Ξ : Context} {e : Key} (he : e ∉ Γ) :
    (Γ.projectKeys Ξ).lookup e = none :=
  Finmap.lookup_eq_none.mpr (fun hm => he (Context.mem_projectKeys.mp hm).2)

/-- Inside a source domain the actual target value is retained verbatim. -/
theorem Context.projectKeys_lookup {Γ Ξ : Context} {e : Key} (he : e ∈ Γ) :
    (Γ.projectKeys Ξ).lookup e = Ξ.lookup e :=
  Option.ext fun _ => Context.lookup_projectKeys.trans (and_iff_left he)

/-- An equivalent whole map induces an equivalent child with the exact source
key domain; no matching target split is supplied by a caller. -/
theorem ContextEquivalent.project_left {Γ Θ Ξ : Context}
    (h : ContextEquivalent (Γ ∪ Θ) Ξ) : ContextEquivalent Γ (Γ.projectKeys Ξ) := by
  intro e
  by_cases he : e ∈ Γ
  · simpa only [Context.projectKeys_lookup he, Finmap.lookup_union_left he] using h e
  · rw [Context.projectKeys_none he, Finmap.lookup_eq_none.mpr he]
    exact .none

/-- GENERAL split derivation from source disjointness and whole-map equivalence.
It preserves each child domain and the exact target finite-map union. -/
theorem ContextEquivalent.split {Γ Θ Ξ : Context} (h : ContextEquivalent (Γ ∪ Θ) Ξ)
    (hd : Finmap.Disjoint Γ Θ) :
    ∃ Γ' Θ', Ξ = Γ' ∪ Θ' ∧ Finmap.Disjoint Γ' Θ' ∧
      ContextEquivalent Γ Γ' ∧ ContextEquivalent Θ Θ' := by
  have hΓ := h.project_left
  have hΘ := (Finmap.union_comm_of_disjoint hd ▸ h).project_left
  refine ⟨Γ.projectKeys Ξ, Θ.projectKeys Ξ, ?_, ?_, hΓ, hΘ⟩
  · refine Finmap.ext_lookup fun e => ?_
    by_cases hg : e ∈ Γ
    · rw [Finmap.lookup_union_left ((hΓ.mem_iff e).mp hg), Context.projectKeys_lookup hg]
    rw [Finmap.lookup_union_right (mt (hΓ.mem_iff e).mpr hg)]
    by_cases ht : e ∈ Θ
    · rw [Context.projectKeys_lookup ht]
    rw [Context.projectKeys_none ht, Finmap.lookup_eq_none, ← h.mem_iff e, Finmap.mem_union]
    exact fun he => he.elim hg ht
  · exact fun e hg ht => hd e ((hΓ.mem_iff e).mpr hg) ((hΘ.mem_iff e).mpr ht)

/-- Equivalent singleton capabilities preserve their exact polarized key. -/
theorem ContextEquivalent.singleton (e : Key) {c d : Capability} (hr : c.Equivalent d) :
    ContextEquivalent (Finmap.singleton e c) (Finmap.singleton e d) :=
  (ContextEquivalent.refl ∅).insert e hr

end Cslib.SessionTypes.Endpoint
