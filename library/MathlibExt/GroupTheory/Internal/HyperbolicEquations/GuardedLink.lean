/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.FiniteShortRule

/-!
# Uniform tests for links in a relative presentation
-/

@[expose] public section

open Set Filter

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal Words

variable {F Γ U : Type*} [Group F] [Group Γ] [Group U] {K : Subgroup F} {H : Set (Subgroup F)}
  {ω : Ultrafilter ℕ}

-- The correction centralizes the centralizer of the specified element.
def Guard (a d : U) : Prop := ∀ x, Commute x a → Commute d x

-- A guard on germs is equivalent to the eventual coordinate condition.
theorem guard_germ_iff {a d : ℕ → Γ} :
    Guard (Germ.ofFun a : Germ (ω : Filter ℕ) Γ) (Germ.ofFun d) ↔
      ∀ᶠ k in ω, Guard (a k) (d k) := by
  classical
  constructor
  · intro h
    by_contra hn
    have hbad := Ultrafilter.eventually_not.mpr hn
    have hex (k : ℕ) : ∃ x, ¬ Guard (a k) (d k) → Commute x (a k) ∧ ¬ Commute (d k) x := by
      by_cases hk : Guard (a k) (d k)
      · exact ⟨1, fun hn => (hn hk).elim⟩
      unfold Guard at hk
      push Not at hk
      obtain ⟨x, hx⟩ := hk
      exact ⟨x, fun _ => hx⟩
    choose x hx using hex
    have hh := h (Germ.ofFun x) (Germ.coe_eq.mpr (hbad.mono fun k hk => (hx k hk).1))
    have he : ∀ᶠ k in ω, Commute (d k) (x k) := Germ.coe_eq.mp hh.eq
    obtain ⟨k, hk, he'⟩ := (hbad.and he).exists
    exact (hx k hk).2 he'
  · intro h x
    induction x using Germ.inductionOn with
    | _ x =>
      intro hx
      have he : ∀ᶠ k in ω, Commute (x k) (a k) := Germ.coe_eq.mp hx.eq
      exact Germ.coe_eq.mpr ((h.and he).mono fun _ hk => hk.1 _ hk.2)

namespace Words.Link

variable (e : Link H)

-- The adjustment between the two conjugating elements along a link.
def correction (f g : F →* U) (c : H → U) : U :=
  (f (Words.read H e.connector))⁻¹ * e.conjugator f g c

private theorem eval_of_guard {a : F} {f g : F →* U} {c : H → U}
    (h : Guard (f a) (e.correction f g c)) (hf : K ≤ f.ker)
    (he : e.rel '' e.pairs ⊆ K.comap (Words.read H))
    (ha : ∀ p ∈ e.pairs, (p.1 : F) * a * (a * p.1)⁻¹ ∈ K) :
    e.rel '' e.pairs ⊆ (Words.eval f g c).ker := by
  rintro _ ⟨p, hp, rfl⟩
  have hpa := MonoidHom.mem_ker.mp (hf (ha p hp))
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at hpa
  have hc := h (f p.1) hpa
  have hp' := MonoidHom.mem_ker.mp (hf (he ⟨p, hp, rfl⟩))
  change f (Words.read H (e.rel p)) = 1 at hp'
  simp only [rel, map_mul, map_inv, read_letter, mul_inv_eq_one] at hp'
  apply (e.rel_iff f g c _).mpr
  let b := f (Words.read H e.connector)
  have heq : e.conjugator f g c = b * e.correction f g c := by
    unfold correction b; rw [mul_inv_cancel_left]
  rw [heq, mul_inv_rev, mul_assoc b _ (f _), hc.eq]
  exact (show b * (f p.1 * e.correction f g c) * ((e.correction f g c)⁻¹ * b⁻¹) =
    b * f p.1 * b⁻¹ by group).trans hp'

end Words.Link

namespace Linked

variable (D : Linked K H) (a : D.links → F)

-- Finite tests on a link including the guard on its correction.
def Tests (f g : F →* U) (c : H → U) : Prop :=
  D.rel ⊆ (Words.eval f g c).ker ∧ ∀ e : D.links, Guard (f (a e)) (e.val.correction f g c)

private theorem tests_iff {φ ψ : ℕ → F →* Γ} :
    (∃ c, D.Tests a (germHom ω φ) (germHom ω ψ) c) ↔
      ∀ᶠ k in ω, ∃ c, D.Tests a (φ k) (ψ k) c := by
  classical
  have : Finite D.links := D.finite_links.to_subtype
  have ht (b : ℕ → H → Γ) : D.Tests a (germHom ω φ) (germHom ω ψ)
      (fun i => Germ.ofFun (fun k => b k i)) ↔ ∀ᶠ k in ω, D.Tests a (φ k) (ψ k) (b k) := by
    unfold Tests
    rw [eval_germs, ker_germHom, eventually_and, eventually_all]
    refine and_congr ?_ (forall_congr' fun e => ?_)
    · exact (D.finite_rel.eventually_all
        (p := fun w k => Words.eval (φ k) (ψ k) (b k) w = 1)).symm
    · unfold Link.correction Link.conjugator
      rw [eval_germs]
      exact guard_germ_iff (a := fun k => φ k (a e))
        (d := fun k => e.val.correction (φ k) (ψ k) (b k))
  constructor
  · rintro ⟨c, hc⟩
    choose b hb using fun i => show ∃ b : ℕ → Γ, Germ.ofFun b = c i from
      Germ.inductionOn (c i) fun b => ⟨b, rfl⟩
    rw [show c = fun i => Germ.ofFun (b i) from funext fun i => (hb i).symm] at hc
    exact ((ht (fun k i => b i k)).mp hc).mono fun k hk => ⟨_, hk⟩
  · intro hh
    have hex (k : ℕ) : ∃ c, (∃ c, D.Tests a (φ k) (ψ k) c) → D.Tests a (φ k) (ψ k) c := by
      by_cases h : ∃ c, D.Tests a (φ k) (ψ k) c
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨1, fun hh => (h hh).elim⟩
    choose b hb using hex
    exact ⟨_, (ht b).mpr (hh.mono hb)⟩

-- Extract a shortening rule from the link tests.
theorem exists_shortRule {cost : (F →* Γ) → ℕ} {φ ψ : ℕ → F →* Γ}
    (ha : ∀ e : D.links, ∀ p ∈ e.val.pairs, (p.1 : F) * a e * (a e * p.1)⁻¹ ∈ K)
    (hm : ∃ c, D.Tests a (germHom ω φ) (germHom ω ψ) c)
    (hlt : ∀ᶠ k in ω, cost (ψ k) < cost (φ k)) :
    ∃ R, ShortRule K H cost R ∧ ∀ᶠ k in ω, φ k ∈ R := by
  refine exists_shortRule_of_test (fun f g => ∃ c, D.Tests a f g c) ?_
    ((D.tests_iff a).mp hm) hlt
  intro ν f g hf hg
  obtain ⟨c, hc, ht⟩ := (D.tests_iff a).mpr hg
  have he : K ≤ (germHom ν f).ker := by rw [ker_germHom, hf]
  refine relative_iff.mpr ⟨c, ?_⟩
  rw [D.presents]
  refine Subgroup.normalClosure_le_normal (Set.union_subset
    (Set.union_subset (tables_le he _ _) hc) ?_)
  intro w hw
  obtain ⟨e, he', hwe⟩ := mem_iUnion₂.mp hw
  exact e.eval_of_guard (ht ⟨e, he'⟩) he (D.sub_links e he') (ha ⟨e, he'⟩) hwe

end Linked

end MathlibExt.GroupTheory.Shortening.Internal
