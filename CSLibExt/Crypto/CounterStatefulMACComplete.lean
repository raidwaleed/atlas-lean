/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games

/-!
# Counter-stateful MACs from nonce-based MACs

This module proves `counterStatefulMAC_secure`: if a nonce-based MAC `S : MACScheme (M × ℕ) K T`
has forgery advantage at most $\varepsilon$ against admissible nonce-respecting adversaries making
at most $q$ queries, then the counter-stateful construction (starting at counter $0$ and
incrementing by $1$ on each signing query) has forgery probability at most $\varepsilon$ against
any $q$-query adversary whose `counterReduction` is admissible.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf
-/

@[expose] public section

namespace Cslib.Crypto.CounterStatefulMAC

open Cslib.Crypto.Framework

/-- Starting at the supplied counter `i`, return `i` with the tag and advance to `i + 1`. The
counter game starts at zero. -/
def counterQueries {M T α : Type*} :
    ℕ → OracleComp M (ℕ × T) α → OracleComp (M × ℕ) T α
  | _, .pure a => .pure a
  | i, .liftBind m next =>
    .liftBind (m, i) fun t => counterQueries (i + 1) (next (i, t))

/-- A stateful forgery `(m, (i, t))` becomes the nonce-based forgery `((m, i), t)`.
The reduction preserves the adversary's coins. -/
def counterReduction {M T R : Type*} (A : MACForger M (ℕ × T) R) :
    MACForger (M × ℕ) T R where
  coins := A.coins
  forge r := PFunctor.FreeM.bind (counterQueries 0 (A.forge r)) fun out =>
    .pure ((out.1, out.2.1), out.2.2)

/-- The counter-stateful MAC forgery experiment. At counter `i`, the signing oracle samples
`t` from `S.tag k (m, i)`, returns `(i, t)`, and increments the counter. Verification of
`(i, t)` uses `S.verify k (m, i) t`; a winning message must never have been signed. -/
noncomputable def counterGame {M K T R : Type*} [DecidableEq M]
    (S : MACScheme (M × ℕ) K T) (A : MACForger M (ℕ × T) R) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    (OracleComp.evalLog (S.tag k) (counterQueries 0 (A.forge r))).map fun p =>
      S.verify k (p.1.1, p.1.2.1) p.1.2.2 &&
        decide (p.1.1 ∉ p.2.map fun entry => entry.1.1)

/-- Every supported signing transcript has distinct nonces. Repeated queries are not
aborted: nonce-respecting security restricts the adversaries. -/
def NonceRespecting {M K T R : Type*} (S : MACScheme (M × ℕ) K T)
    (A : MACForger (M × ℕ) T R) : Prop :=
  ∀ k ∈ S.gen.support, ∀ r ∈ A.coins.support,
    ∀ p ∈ (OracleComp.evalLog (S.tag k) (A.forge r)).support,
      (p.2.map fun entry => entry.1.2).Nodup

private lemma isQueryBounded_counterQueries {M T α : Type*} :
    ∀ {q : ℕ} {c : OracleComp M (ℕ × T) α}, FreeM.IsQueryBounded q c →
      ∀ i : ℕ, FreeM.IsQueryBounded q (counterQueries i c)
  | _, .pure _, _, _ => trivial
  | 0, .liftBind _ _, hc, _ => hc
  | _ + 1, .liftBind _ _, hc, i => fun t => isQueryBounded_counterQueries (hc (i, t)) (i + 1)

private lemma isQueryBounded_bind_pure {X Y α β : Type*} (g : α → β) :
    ∀ {q : ℕ} {c : OracleComp X Y α}, FreeM.IsQueryBounded q c →
      FreeM.IsQueryBounded q (PFunctor.FreeM.bind c fun a => .pure (g a))
  | _, .pure _, _ => trivial
  | 0, .liftBind _ _, hc => hc
  | _ + 1, .liftBind _ _, hc => fun y => isQueryBounded_bind_pure g (hc y)

private lemma queryBounded_counterReduction {M T R : Type*} {q : ℕ}
    {A : MACForger M (ℕ × T) R} (hQueries : A.QueryBounded q) :
    (counterReduction A).QueryBounded q := fun r =>
  isQueryBounded_bind_pure (fun out : M × (ℕ × T) => ((out.1, out.2.1), out.2.2))
    (isQueryBounded_counterQueries (hQueries r) 0)

private lemma evalLog_bind_pure {X Y α β : Type*} (O : X → PMF Y) (g : α → β) :
    ∀ c : OracleComp X Y α,
      OracleComp.evalLog O (PFunctor.FreeM.bind c fun a => .pure (g a)) =
        (OracleComp.evalLog O c).map fun p => (g p.1, p.2)
  | .pure a => by
    change PMF.pure (g a, []) = (PMF.pure (a, [])).map fun p => (g p.1, p.2)
    exact (PMF.pure_map (fun p : α × List (X × Y) => (g p.1, p.2)) (a, [])).symm
  | .liftBind x k => by
    change (O x).bind (fun y =>
      (OracleComp.evalLog O (PFunctor.FreeM.bind (k y) fun a => .pure (g a))).map
        fun p => (p.1, (x, y) :: p.2)) =
      ((O x).bind fun y => (OracleComp.evalLog O (k y)).map fun p => (p.1, (x, y) :: p.2)).map
        fun p => (g p.1, p.2)
    rw [PMF.map_bind]
    congr 1
    funext y
    rw [evalLog_bind_pure O g (k y), PMF.map_comp, PMF.map_comp]
    rfl

private lemma counterQueries_log_ge_and_nodup {M T α : Type*} (O : (M × ℕ) → PMF T) :
    ∀ (c : OracleComp M (ℕ × T) α) (i : ℕ)
      (p : α × List ((M × ℕ) × T)),
      p ∈ (OracleComp.evalLog O (counterQueries i c)).support →
        (∀ entry ∈ p.2, i ≤ entry.1.2) ∧ (p.2.map fun entry => entry.1.2).Nodup
  | .pure a, i, p, hp => by
    rw [counterQueries, OracleComp.evalLog_pure, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨fun _ h => (by cases h), List.nodup_nil⟩
  | .liftBind m next, i, p, hp => by
    rw [counterQueries, OracleComp.evalLog_liftBind, PMF.mem_support_bind_iff] at hp
    obtain ⟨t, _, hp'⟩ := hp
    rw [PMF.mem_support_map_iff] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    obtain ⟨hge, hnodup⟩ := counterQueries_log_ge_and_nodup O (next (i, t)) (i + 1) q hq
    refine ⟨?_, ?_⟩
    · intro entry hentry
      simp only [List.mem_cons] at hentry
      rcases hentry with rfl | hmem
      · exact le_rfl
      · exact Nat.le_of_succ_le (hge entry hmem)
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnodup⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨entry, hentry, heq⟩ := hmem
      have := hge entry hentry
      dsimp only at heq
      omega

private lemma nonceRespecting_counterReduction {M K T R : Type*}
    (S : MACScheme (M × ℕ) K T) (A : MACForger M (ℕ × T) R) :
    NonceRespecting S (counterReduction A) := by
  intro k _ r _ p hp
  change p ∈ (OracleComp.evalLog (S.tag k)
    (PFunctor.FreeM.bind (counterQueries 0 (A.forge r))
      fun out => .pure ((out.1, out.2.1), out.2.2))).support at hp
  rw [evalLog_bind_pure, PMF.mem_support_map_iff] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (counterQueries_log_ge_and_nodup (S.tag k) (A.forge r) 0 q hq).2

private lemma winProb_counterGame_le_macAdvantage {M K T R : Type*} [DecidableEq M]
    (S : MACScheme (M × ℕ) K T) (A : MACForger M (ℕ × T) R) :
    winProb (counterGame S A) ≤ macAdvantage S (counterReduction A) := by
  rw [macAdvantage, winProb, winProb]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  unfold counterGame macGame counterReduction
  dsimp only
  simp only [evalLog_bind_pure, PMF.map_comp, Function.comp_def, PMF.bind_apply, PMF.map_apply]
  gcongr with k r p
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    simp only [eq_comm (a := true), Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    refine ⟨h1.1, fun hmem => h1.2 ?_⟩
    rw [List.mem_map] at hmem ⊢
    obtain ⟨entry, hentry, heq⟩ := hmem
    exact ⟨entry, hentry, congrArg Prod.fst heq⟩
  · exact zero_le
  · exact le_rfl

/-- **Counter-stateful MACs from nonce-based MACs.** A nonce-based MAC is represented by
`MACScheme (M × ℕ) K T`, with the nonce supplied explicitly to tagging and verification.
If its forgery probability is at most `ε` for admissible nonce-respecting adversaries making
at most `q` signing queries, the counter-stateful construction has forgery probability at most
`ε` for any `q`-query adversary whose `counterReduction` is admissible.

Signing starts at zero, returns `(i, S(k, m, i))`, and increments the unbounded natural counter;
verification uses `V(k, m, t, i)`. Tagging may be randomized. The nonce-based experiment is
`macGame` on message/nonce pairs; the stateful experiment retains ordinary message freshness.
The admissible class is supplied explicitly: computational security uses an efficient class
closed under this reduction, rather than identifying efficiency with a query bound.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf -/
theorem counterStatefulMAC_secure {M K T R : Type*} [DecidableEq M]
    (S : MACScheme (M × ℕ) K T) (q : ℕ) (ε : ℝ)
    (admissible : MACForger (M × ℕ) T R → Prop)
    (hSecure : ∀ B, admissible B → B.QueryBounded q → NonceRespecting S B →
      macAdvantage S B ≤ ε)
    (A : MACForger M (ℕ × T) R) (hAdmissible : admissible (counterReduction A))
    (hQueries : A.QueryBounded q) :
    winProb (counterGame S A) ≤ ε :=
  (winProb_counterGame_le_macAdvantage S A).trans
    (hSecure (counterReduction A) hAdmissible
      (queryBounded_counterReduction hQueries)
      (nonceRespecting_counterReduction S A))

end Cslib.Crypto.CounterStatefulMAC

end
