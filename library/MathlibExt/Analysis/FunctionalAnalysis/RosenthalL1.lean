/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Rosenthal's `ℓ¹` theorem

This file proves that every bounded sequence in a real or complex normed space (not necessarily
complete; the Banach-space case is the classical statement) has either a weakly Cauchy
subsequence or a subsequence with a uniform `ℓ¹` lower bound.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.RosenthalL1Wanted

/-- Fusion. Attach a set `M s` of natural numbers to every state `s`, and suppose that at every
stage `n`, from every state `s`, one can choose a point `m ∈ M s` and a state `s'` with `r n s m s'`
such that `M s'` consists of elements of `M s` larger than `m`. If there is a state `s₀`, then there
are states `S n` and a strictly increasing sequence of points `p n` such that `p k ∈ M (S n)` for
all `n` and `k ≥ n`, and `r n (S n) (p n) (S (n + 1))` for every `n`. -/
private theorem rosenthal_fusion {σ : Type*} (M : σ → Set ℕ) {r : ℕ → σ → ℕ → σ → Prop}
    (h : ∀ n s, ∃ m ∈ M s, ∃ s', M s' ⊆ M s \ Set.Iic m ∧ r n s m s') (s₀ : σ) :
    ∃ (S : ℕ → σ) (p : ℕ → ℕ), StrictMono p ∧ (∀ n, ∀ k ≥ n, p k ∈ M (S n)) ∧
      ∀ n, r n (S n) (p n) (S (n + 1)) := by
  choose p hp next hnext hr using h
  let S : ℕ → σ := fun n => Nat.rec s₀ next n
  have hS : Antitone fun n => M (S n) :=
    antitone_nat_of_succ_le fun n => (hnext n (S n)).trans Set.sdiff_subset
  exact ⟨S, fun n => p n (S n),
    strictMono_nat_of_lt_succ fun n => not_le.1 (hnext n (S n) (hp _ _)).2,
    fun _ _ hk => hS hk (hp _ _), fun n => hr n (S n)⟩

/-- The set `M` accepts the finite sequence `s` if every strictly increasing sequence that starts
with `s` and has all its later terms in `M` has an initial segment in `𝒜`. -/
private def RosenthalAccepts (𝒜 : Set (List ℕ)) (s : List ℕ) (M : Set ℕ) : Prop :=
  ∀ (φ : ℕ → ℕ) (n : ℕ), StrictMono φ → (List.range n).map φ = s → (∀ i ≥ n, φ i ∈ M) →
    ∃ k, (List.range k).map φ ∈ 𝒜

/-- The set `M` rejects the finite sequence `s` if no infinite subset of `M` accepts `s`. -/
private def RosenthalRejects (𝒜 : Set (List ℕ)) (s : List ℕ) (M : Set ℕ) : Prop :=
  ∀ M' ⊆ M, M'.Infinite → ¬RosenthalAccepts 𝒜 s M'

/-- If an infinite set `M` rejects every member of a finite set `F` of finite sequences, then there
are `m ∈ M` and an infinite set of elements of `M` larger than `m` that rejects `s ++ [m]` for every
`s ∈ F`. -/
private theorem rosenthal_rejects_append {𝒜 F : Set (List ℕ)} (hF : F.Finite) {M : Set ℕ}
    (hM : M.Infinite) (hrej : ∀ s ∈ F, RosenthalRejects 𝒜 s M) :
    ∃ m ∈ M, ∃ M' ⊆ M \ Set.Iic m, M'.Infinite ∧ ∀ s ∈ F, RosenthalRejects 𝒜 (s ++ [m]) M' := by
  by_contra! hcon
  -- otherwise there are points `p n` and `s n ∈ F` such that the set of all points after `p n`
  -- accepts `s n ++ [p n]`
  obtain ⟨S, p, hp, hS, hr⟩ := rosenthal_fusion (σ := {M' : Set ℕ // M' ⊆ M ∧ M'.Infinite})
    Subtype.val (r := fun _ _ m M' => ∃ s : F, RosenthalAccepts 𝒜 (s ++ [m]) M'.1)
    (fun _ ⟨M₁, hM₁, hinf⟩ => by
      obtain ⟨m, hm⟩ := hinf.nonempty
      obtain ⟨s, hs, h⟩ := hcon m (hM₁ hm) (M₁ \ Set.Iic m) (Set.sdiff_subset_sdiff_left hM₁)
        (hinf.sdiff (Set.finite_Iic m))
      simp only [RosenthalRejects, not_forall, not_not] at h
      obtain ⟨M', hM', hinf', hacc⟩ := h
      exact ⟨m, hm, ⟨M', hM'.trans (Set.sdiff_subset.trans hM₁), hinf'⟩, hM', ⟨s, hs⟩, hacc⟩)
    ⟨M, subset_rfl, hM⟩
  choose s hs using hr
  have := hF.to_subtype
  -- infinitely many `s n` equal the same `t ∈ F`, and the corresponding points form a set that
  -- accepts `t`
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber s
  refine hrej t t.2 (p '' (s ⁻¹' {t})) (Set.image_subset_iff.2 fun n _ => (S n).2.1 (hS n n le_rfl))
    ((Set.infinite_coe_iff.1 ht).image hp.injective.injOn) fun φ n hφ hφt hφp => ?_
  obtain ⟨j, rfl, hj⟩ := hφp n le_rfl
  refine hs j φ (n + 1) hφ (by simp [List.range_succ, hφt, hj]) fun i hi => ?_
  obtain ⟨k, -, hk⟩ := hφp i (Nat.le_of_succ_le hi)
  exact hk ▸ hS _ k (hp.lt_iff_lt.1 (by rw [hj, hk]; exact hφ hi))

/-- The Nash-Williams/Galvin-Prikry Ramsey theorem for the open set of all sequences with an initial
segment in `𝒜`: for every set `𝒜` of finite sequences of natural numbers, every infinite set `M` of
natural numbers has an infinite subset `N` such that either every strictly increasing sequence in
`N` has an initial segment in `𝒜`, or no strictly increasing sequence in `N` has one. -/
private theorem rosenthal_open_ramsey (𝒜 : Set (List ℕ)) {M : Set ℕ} (hM : M.Infinite) :
    ∃ N ⊆ M, N.Infinite ∧
      ((∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, φ n ∈ N) → ∃ n, (List.range n).map φ ∈ 𝒜) ∨
        ∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, φ n ∈ N) → ∀ n, (List.range n).map φ ∉ 𝒜) := by
  by_cases hrej : RosenthalRejects 𝒜 [] M
  · -- a state is a finite set of finite sequences, among them `[]`, with an infinite subset of `M`
    -- that rejects each of them; a step with the point `m` adds `t ++ [m]` for each `t` in the set
    obtain ⟨S, p, hp, hS, hr⟩ := rosenthal_fusion
      (σ := {s : Set (List ℕ) × Set ℕ // [] ∈ s.1 ∧ s.1.Finite ∧ s.2 ⊆ M ∧ s.2.Infinite ∧
        ∀ t ∈ s.1, RosenthalRejects 𝒜 t s.2})
      (fun s => s.1.2) (r := fun _ s m s' => ∀ t ∈ s.1.1, t ∈ s'.1.1 ∧ t ++ [m] ∈ s'.1.1)
      (fun _ ⟨⟨F, M₁⟩, hF₀, hF, hM₁, hinf, h⟩ => by
        obtain ⟨m, hm, M', hM', hinf', h'⟩ := rosenthal_rejects_append hF hinf h
        have hsub := hM'.trans Set.sdiff_subset
        refine ⟨m, hm, ⟨(F ∪ (· ++ [m]) '' F, M'), Or.inl hF₀, hF.union (hF.image _),
          hsub.trans hM₁, hinf', ?_⟩, hM', fun t ht => ⟨Or.inl ht, Or.inr ⟨t, ht, rfl⟩⟩⟩
        rintro _ (ht | ⟨t, ht, rfl⟩)
        exacts [fun M'' hM'' => h _ ht M'' (hM''.trans hsub), h' t ht])
      ⟨({[]}, M), rfl, Set.finite_singleton _, subset_rfl, hM, by rintro _ rfl; exact hrej⟩
    refine ⟨Set.range p, Set.range_subset_iff.2 fun n => (S n).2.2.2.1 (hS n n le_rfl),
      Set.infinite_range_of_injective hp.injective, Or.inr fun φ hφ hφp n hn => ?_⟩
    choose θ hθ using hφp
    have hmono : Monotone fun n => (S n).1.1 := monotone_nat_of_le_succ fun n t ht => (hr n t ht).1
    have hseg : ∀ n, (List.range n).map φ ∈ (S (θ n)).1.1 := fun n => by
      induction n with
      | zero => exact (S (θ 0)).2.1
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, ← hθ n]
        exact hmono (hp.lt_iff_lt.1 (by rw [hθ, hθ]; exact hφ n.lt_succ_self)) (hr _ _ ih).2
    -- so some infinite set rejects the initial segment of length `n`, which is therefore not in `𝒜`
    obtain ⟨-, -, -, hinf, h⟩ := (S (θ n)).2
    exact h _ (hseg n) _ subset_rfl hinf fun ψ k _ hk _ => ⟨k, hk ▸ hn⟩
  · simp only [RosenthalRejects, not_forall, not_not] at hrej
    obtain ⟨N, hN, hinf, h⟩ := hrej
    exact ⟨N, hN, hinf, Or.inl fun φ hφ hφN => h φ 0 hφ rfl fun i _ => hφN i⟩

/-- A sequence `y` in a real or complex normed space alternates between the scalars `u` and `v` if
some continuous linear functional of norm at most `R` is within `ε` of `u` at every term of `y` of
even index and within `ε` of `v` at every term of odd index. -/
private def RosenthalAlternates {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u v : 𝕜) (ε R : ℝ) (y : ℕ → E) : Prop :=
  ∃ g : E →L[𝕜] 𝕜, ‖g‖ ≤ R ∧ ∀ i, dist (g (y i)) (if Even i then u else v) ≤ ε

/-- For every sequence `x` in a real or complex normed space, all scalars `u`, `v` and all reals
`ε`, `R`, every infinite set `M` of natural numbers has an infinite subset `N` such that either
`RosenthalAlternates u v ε R (x ∘ φ)` for no strictly increasing sequence `φ` in `N`, or
`RosenthalAlternates u v ε R (x ∘ φ)` for every strictly increasing sequence `φ` in `N`. -/
private theorem rosenthal_closed_ramsey {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : ℕ → E) (u v : 𝕜) (ε R : ℝ) {M : Set ℕ} (hM : M.Infinite) :
    ∃ N ⊆ M, N.Infinite ∧
      ((∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, φ n ∈ N) → ¬RosenthalAlternates u v ε R (x ∘ φ)) ∨
        ∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, φ n ∈ N) → RosenthalAlternates u v ε R (x ∘ φ)) := by
  obtain ⟨N, hNM, hN, h⟩ := rosenthal_open_ramsey {s | ¬∃ g : E →L[𝕜] 𝕜, ‖g‖ ≤ R ∧
    ∀ i (hi : i < s.length), dist (g (x s[i])) (if Even i then u else v) ≤ ε} hM
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    Set.mem_ofPred_eq, not_not] at h
  refine ⟨N, hNM, hN, h.imp (fun h φ hφ hφN ⟨g, hg, hgφ⟩ => ?_) fun h φ hφ hφN => ?_⟩
  · obtain ⟨n, hn⟩ := h φ hφ hφN
    exact hn ⟨g, hg, fun i _ => hgφ i⟩
  · -- finitely many of the conditions at a time suffice, by weak-* compactness
    have hK := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) R
    obtain ⟨g, hg, hgφ⟩ := hK.inter_iInter_nonempty
      (fun i => {g | dist (g (x (φ i))) (if Even i then u else v) ≤ ε})
      (fun i => isClosed_le ((WeakDual.eval_continuous _).dist continuous_const) continuous_const)
      fun t => by
        obtain ⟨g, hg, hgφ⟩ := h φ hφ hφN (t.sup id + 1)
        exact ⟨StrongDual.toWeakDual g, by simpa using hg, Set.mem_iInter₂.2 fun i hi =>
          hgφ i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
    exact ⟨WeakDual.toStrongDual g, by simpa using hg, Set.mem_iInter.1 hgφ⟩

/-- **Uniform $\ell^1$ lower bound.** Let $E$ be a normed space over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$. A sequence $(y_i)_{i \in \mathbb{N}}$ in $E$ has a uniform $\ell^1$ lower bound when
there is a real $c > 0$ such that $\|\sum_i a_i y_i\| \ge c \sum_i |a_i|$ for every finitely
supported sequence $(a_i)_{i \in \mathbb{N}}$ of scalars in $\mathbb{K}$, both sums running over
the finitely many $i$ with $a_i \ne 0$. -/
def HasUniformL1LowerBound {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (y : ℕ → E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a : ℕ →₀ 𝕜),
    ‖∑ i ∈ a.support, a i • y i‖ ≥ c * ∑ i ∈ a.support, ‖a i‖

/-- Let `y` be a sequence in a real or complex normed space, and let `0 < ε`, `0 < R` and
`8 * ε ≤ dist u v`. If for every set `P` of natural numbers some continuous linear functional of
norm at most `R` is within `ε` of `v` at `y i` for every `i ∈ P` and within `ε` of `u` at `y i` for
every `i ∉ P`, then `y` has a uniform `ℓ¹` lower bound. -/
private theorem rosenthal_uniform_lower_bound {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {y : ℕ → E} {u v : 𝕜} {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (huv : 8 * ε ≤ dist u v) (h : ∀ P : Set ℕ, ∃ g : E →L[𝕜] 𝕜, ‖g‖ ≤ R ∧
      (∀ i ∈ P, dist (g (y i)) v ≤ ε) ∧ ∀ i ∉ P, dist (g (y i)) u ≤ ε) :
    HasUniformL1LowerBound (𝕜 := 𝕜) y := by
  refine ⟨ε / R, div_pos hε hR, fun a => ?_⟩
  set Y := ∑ i ∈ a.support, a i • y i with hY
  set T := ∑ i ∈ a.support, ‖a i‖ with hT
  -- for `ℓ` the real or the imaginary part, compare the functionals that belong to the set of all
  -- `i` with `0 ≤ ℓ (a i * (v - u))` and to its complement
  have key : ∀ ℓ : 𝕜 →+ ℝ, (∀ w, ℓ w ≤ ‖w‖) →
      ∑ i ∈ a.support, |ℓ (a i * (v - u))| ≤ 2 * (R * ‖Y‖) + 2 * (ε * T) := fun ℓ hℓ => by
    obtain ⟨g, hg, hgv, hgu⟩ := h {i | 0 ≤ ℓ (a i * (v - u))}
    obtain ⟨g', hg', hgv', hgu'⟩ := h {i | 0 ≤ ℓ (a i * (v - u))}ᶜ
    have hterm : ∀ i, |ℓ (a i * (v - u))| ≤
        ℓ (a i * (g (y i) - g' (y i))) + 2 * (ε * ‖a i‖) := fun i => by
      have hle : ∀ {b c}, dist (g (y i)) b ≤ ε → dist (g' (y i)) c ≤ ε →
          ℓ (a i * (b - c)) ≤ ℓ (a i * (g (y i) - g' (y i))) + 2 * (ε * ‖a i‖) := fun hb hc => by
        rw [← sub_le_iff_le_add', ← map_sub, ← mul_sub]
        refine (hℓ _).trans ?_
        rw [norm_mul, ← dist_eq_norm, dist_comm]
        linarith [mul_le_mul_of_nonneg_left (dist_sub_sub_le_of_le hb hc) (norm_nonneg (a i))]
      rcases le_or_gt 0 (ℓ (a i * (v - u))) with hi | hi
      · rw [abs_of_nonneg hi]
        exact hle (hgv i hi) (hgu' i (not_not.2 hi))
      · rw [abs_of_neg hi, ← map_neg, ← mul_neg, neg_sub]
        exact hle (hgu i hi.not_ge) (hgv' i hi.not_ge)
    have hsum : ∑ i ∈ a.support, (ℓ (a i * (g (y i) - g' (y i))) + 2 * (ε * ‖a i‖)) =
        ℓ (g Y - g' Y) + 2 * (ε * T) := by
      simp [hY, hT, Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
    linarith [Finset.sum_le_sum fun i (_ : i ∈ a.support) => hterm i, hℓ (g Y - g' Y),
      norm_sub_le (g Y) (g' Y), g.le_of_opNorm_le hg Y, g'.le_of_opNorm_le hg' Y]
  have hnorm : ∀ w : 𝕜, ‖w‖ ≤ |RCLike.re w| + |RCLike.im w| := fun w => by
    nlinarith [RCLike.norm_sq_eq_def (z := w), abs_mul_abs_self (RCLike.re w),
      abs_mul_abs_self (RCLike.im w), abs_nonneg (RCLike.re w), abs_nonneg (RCLike.im w)]
  have hsum : dist u v * T ≤ ∑ i ∈ a.support, |RCLike.re (a i * (v - u))| +
      ∑ i ∈ a.support, |RCLike.im (a i * (v - u))| := by
    rw [hT, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [dist_eq_norm', mul_comm, ← norm_mul]
    exact hnorm _
  have hT₀ : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hR]
  linarith [key RCLike.re RCLike.re_le_norm, key RCLike.im RCLike.im_le_norm,
    mul_le_mul_of_nonneg_right huv hT₀]

/-- Let `x` be a sequence in a real or complex normed space, let `0 < ε`, `0 < R` and
`8 * ε ≤ dist u v`, and let `N` be an infinite set of natural numbers such that
`RosenthalAlternates u v ε R (x ∘ φ)` for every strictly increasing sequence `φ` in `N`. Then some
subsequence of `x` has a uniform `ℓ¹` lower bound. -/
private theorem rosenthal_exists_uniform_lower_bound {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : ℕ → E} {u v : 𝕜} {ε R : ℝ} (hε : 0 < ε)
    (hR : 0 < R) (huv : 8 * ε ≤ dist u v) {N : Set ℕ} (hN : N.Infinite)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, φ n ∈ N) → RosenthalAlternates u v ε R (x ∘ φ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ HasUniformL1LowerBound (𝕜 := 𝕜) (x ∘ φ) := by
  classical
  obtain ⟨ψ, hψ, hψN⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 hN)
  refine ⟨fun i => ψ (3 * i + 1), fun i j hij => hψ (by omega),
    rosenthal_uniform_lower_bound hε hR huv fun P => ?_⟩
  -- `ψ ∘ θ` takes the value `ψ (3 * i + 1)` at the odd index `2 * i + 1` if `i ∈ P`, and at the
  -- even index `2 * i` if `i ∉ P`
  let θ : ℕ → ℕ := fun n => 3 * (n / 2) + n % 2 + if n / 2 ∈ P then 0 else 1
  have hθ : StrictMono θ := strictMono_nat_of_lt_succ fun n => by
    rcases n.mod_two_eq_zero_or_one with hn | hn
    · simp only [θ, show (n + 1) / 2 = n / 2 by omega]
      omega
    · simp only [θ]
      split_ifs <;> omega
  obtain ⟨g, hg, hgθ⟩ := h (ψ ∘ θ) (hψ.comp hθ) fun n => hψN _
  refine ⟨g, hg, fun i hi => ?_, fun i hi => ?_⟩
  · simpa [θ, show (2 * i + 1) / 2 = i by omega, hi, Nat.add_mod] using hgθ (2 * i + 1)
  · simpa [θ, hi] using hgθ (2 * i)

/--
**Rosenthal's $\ell^1$ theorem.** Let $E$ be a normed space (not necessarily complete) over
$\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$ and let $(x_n)_{n \in \mathbb{N}}$ be a bounded sequence
in $E$. Then there is a strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$ such that
either the subsequence $(x_{\varphi(n)})_{n \in \mathbb{N}}$ is weakly Cauchy, that is, for every
continuous linear functional $f : E \to \mathbb{K}$ and every real $\varepsilon > 0$ there is $N$
with $|f(x_{\varphi(m)}) - f(x_{\varphi(n)})| < \varepsilon$ for all $m, n \ge N$, or
$(x_{\varphi(n)})_{n \in \mathbb{N}}$ has a uniform $\ell^1$ lower bound. Rosenthal's theorem for
a Banach space $E$ is the special case.

Proves `Wanted` entry `rosenthal_l1`.

Proof: We use the Nash-Williams/Galvin-Prikry Ramsey route, following Rosenthal's 1974 theorem,
Albiac and Kalton, Sections 10.1–10.2, and Farahat's 1974 proof.

Source: H. P. Rosenthal,
A Characterization of Banach Spaces Containing l1, PNAS 71 (1974), 2411–2413,
DOI 10.1073/pnas.71.6.2411, ℓ¹ dichotomy theorem; Bourgain et al., extensions; Lean states
the `RCLike` normed-space (completeness not assumed) bounded `Set.range` dichotomy with
`StrictMono φ` and `HasUniformL1LowerBound` defined via `ℕ →₀ 𝕜` finitely supported
coefficients; the source's Banach-space statement is the special case.
-/
public theorem rosenthal_l1
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : ℕ → E) (hx : Bornology.IsBounded (Set.range x)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ),
      (∀ (f : E →L[𝕜] 𝕜) (ε : ℝ), 0 < ε →
        ∃ N, ∀ m n, N ≤ m → N ≤ n → ‖f (x (φ m)) - f (x (φ n))‖ < ε) ∨
      HasUniformL1LowerBound (𝕜 := 𝕜) (x ∘ φ) := by
  by_cases H : ∃ (u v : 𝕜) (ε R : ℝ) (N : Set ℕ), 0 < ε ∧ 0 < R ∧ 8 * ε ≤ dist u v ∧ N.Infinite ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, φ n ∈ N) → RosenthalAlternates u v ε R (x ∘ φ)
  · obtain ⟨u, v, ε, R, N, hε, hR, huv, hN, h⟩ := H
    obtain ⟨φ, hφ, hb⟩ := rosenthal_exists_uniform_lower_bound hε hR huv hN h
    exact ⟨φ, hφ, Or.inr hb⟩
  -- otherwise diagonalise over a dense sequence of parameters `u n`, `v n`, `ε n`, `R n`
  obtain ⟨u, v, ε, R, hd⟩ : ∃ (u v : ℕ → 𝕜) (ε R : ℕ → ℝ),
      DenseRange fun n => (u n, v n, ε n, R n) :=
    ⟨_, _, _, _, TopologicalSpace.denseRange_denseSeq (𝕜 × 𝕜 × ℝ × ℝ)⟩
  obtain ⟨S, p, hp, hS, hr⟩ := rosenthal_fusion (σ := {N : Set ℕ // N.Infinite}) Subtype.val
    (r := fun n _ _ N => 0 < ε n → 0 < R n → 8 * ε n ≤ dist (u n) (v n) → ∀ φ : ℕ → ℕ,
      StrictMono φ → (∀ i, φ i ∈ N.1) → ¬RosenthalAlternates (u n) (v n) (ε n) (R n) (x ∘ φ))
    (fun n ⟨M, hM⟩ => by
      obtain ⟨m, hm⟩ := hM.nonempty
      obtain ⟨N, hNM, hN, h⟩ := rosenthal_closed_ramsey x (u n) (v n) (ε n) (R n)
        (hM.sdiff (Set.finite_Iic m))
      exact ⟨m, hm, ⟨N, hN⟩, hNM, fun hε hR huv =>
        h.resolve_right fun h => H ⟨_, _, _, _, N, hε, hR, huv, hN, h⟩⟩)
    ⟨Set.univ, Set.infinite_univ⟩
  refine ⟨p, hp, Or.inl fun f δ hδ => ?_⟩
  suffices hf : CauchySeq fun n => f (x (p n)) by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf δ hδ
    exact ⟨N, fun m n hm hn => by simpa [dist_eq_norm] using hN m hm n hn⟩
  -- the bounded sequence `f (x (p n))` converges unless it has two cluster points `c ≠ e`
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hx
  have hK := isCompact_closedBall (0 : 𝕜) (‖f‖ * B)
  have hmem : ∀ᶠ n in Filter.atTop, f (x (p n)) ∈ Metric.closedBall 0 (‖f‖ * B) :=
    Filter.Eventually.of_forall fun n => by simpa using f.le_opNorm_of_le (hB _ ⟨p n, rfl⟩)
  obtain ⟨c, -, hc⟩ := hK.exists_mapClusterPt (Filter.tendsto_principal.2 hmem)
  refine (hK.tendsto_nhds_of_unique_mapClusterPt (y := c) hmem fun e _ he => ?_).cauchySeq
  by_contra hne
  have hce : 0 < dist c e := dist_pos.2 (Ne.symm hne)
  obtain ⟨n, hcu, hev, hε, huv, hR⟩ : ∃ n, dist c (u n) < ε n ∧ dist e (v n) < ε n ∧ 0 < ε n ∧
      8 * ε n < dist (u n) (v n) ∧ ‖f‖ < R n := by
    refine hd.exists_mem_open (s := {t | dist c t.1 < t.2.2.1 ∧ dist e t.2.1 < t.2.2.1 ∧
      0 < t.2.2.1 ∧ 8 * t.2.2.1 < dist t.1 t.2.1 ∧ ‖f‖ < t.2.2.2}) ?_
      ⟨(c, e, dist c e / 9, ‖f‖ + 1), ?_⟩
    · refine (isOpen_lt ?_ ?_).and <| (isOpen_lt ?_ ?_).and <| (isOpen_lt ?_ ?_).and <|
        (isOpen_lt ?_ ?_).and <| isOpen_lt ?_ ?_ <;> fun_prop
    · simp only [Set.mem_ofPred_eq, dist_self]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  -- then `f` alternates between the balls around `u n` and `v n` along a subsequence
  have hfreq : ∀ i : ℕ, ∃ᶠ k in Filter.atTop,
      n < k ∧ dist (f (x (p k))) (if Even i then u n else v n) ≤ ε n := fun i => by
    have : ∃ᶠ k in Filter.atTop, f (x (p k)) ∈ Metric.ball (if Even i then u n else v n) (ε n) := by
      split_ifs
      exacts [hc.frequently (Metric.isOpen_ball.mem_nhds hcu),
        he.frequently (Metric.isOpen_ball.mem_nhds hev)]
    exact (this.and_eventually (Filter.eventually_gt_atTop n)).mono fun k hk => ⟨hk.2, hk.1.le⟩
  obtain ⟨θ, hθ, hfθ⟩ := Filter.extraction_forall_of_frequently hfreq
  exact hr n hε ((norm_nonneg f).trans_lt hR) huv.le (p ∘ θ) (hp.comp hθ)
    (fun i => hS _ _ (hfθ i).1) ⟨f, hR.le, fun i => (hfθ i).2⟩

end MathlibExt.Analysis.FunctionalAnalysis.RosenthalL1Wanted
