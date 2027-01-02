/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Adaptive draws from a source of independent draws

A procedure reads, one after another, draws from a store of independent random variables, and
chooses which kind of draw to read next from what it has seen so far. Does each draw, given the
past, have its own law, and is the unread part of the store still fresh?

* `IsDrawSource`: a law $\tau$ on a space $\Xi$ with read maps $\Phi_c : \Xi \to X \times \Xi$,
  one for each kind $c$, such that $\tau \circ \Phi_c^{-1} = \nu_c \otimes \tau$: the draw read
  has law $\nu_c$ and is independent of the rest, which has law $\tau$ again.
* `IsDrawSource.map_read`: if the past has law $\mu$ and is independent of the source, the kind
  $c(\gamma)$ is a measurable function of the past $\gamma$ and the update $u$ is measurable, the
  updated past has law $(\mu \otimes \nu_{c(\cdot)}) \circ u^{-1}$ and is independent of the rest
  of the source, which has law $\tau$.
* `isDrawSource_table`: a table of independent entries, with the entries of column $c$ of law
  $\nu_c$, read by taking the first entry of a column and moving the column up by one.
* `isDrawSource_sequence`: a sequence of independent draws of one law, read by taking the first
  entry and moving the sequence up by one.
* `IsDrawSource.prod_left`, `IsDrawSource.prod_right`: a source together with an independent
    factor, read in the source.

**Reading.** Given the past, a draw from a table of independent samples has the law of the
chosen column, which may depend on the past. The remaining table has its original law and is
independent of both the past and the draw. This allows the same argument at the next step.

## Conventions

The kinds form a countable type with measurable singletons, so that a kind chosen measurably from
the past gives a kernel; the laws are probability measures.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory

variable {C X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]

/-- **A source of independent draws: a law $\tau$ on a measurable space $\Xi$ together with, for
each kind $c$, a measurable read map $\Phi_c : \Xi \to X \times \Xi$ and a law $\nu_c$ on $X$, such
that the image of $\tau$ under $\Phi_c$ is $\nu_c \otimes \tau$ for every $c$: the draw read has law
$\nu_c$, and it is independent of the rest of the source, which has the law $\tau$ again.**

Source: introduced here as notation. -/
def IsDrawSource (τ : Measure Ξ) (ν : C → Measure X) (Φ : C → Ξ → X × Ξ) : Prop :=
  (∀ c, Measurable (Φ c)) ∧ ∀ c, τ.map (Φ c) = (ν c).prod τ

section Read

variable {Γ Γ' : Type*} [MeasurableSpace Γ] [MeasurableSpace Γ'] [MeasurableSpace C]
  [Countable C] [MeasurableSingletonClass C]

/-- **Reading a source after a measurable choice of the kind is measurable: for a family of
measurable read maps $\Phi_c : \Xi \to X \times \Xi$ indexed by a countable type with measurable
singletons, a measurable choice $c : \Gamma \to C$ of the kind and a measurable update
$u : \Gamma \times X \to \Gamma'$, the map that sends $(\gamma, \xi)$ to
$u(\gamma, x)$ and the rest $\xi'$, where $(x, \xi') = \Phi_{c(\gamma)}(\xi)$, is measurable.**

Source: derived here. -/
theorem measurable_read {Φ : C → Ξ → X × Ξ} (hΦ : ∀ c, Measurable (Φ c)) {c : Γ → C}
    (hc : Measurable c) {u : Γ × X → Γ'} (hu : Measurable u) :
    Measurable fun p : Γ × Ξ ↦ (u (p.1, (Φ (c p.1) p.2).1), (Φ (c p.1) p.2).2) := by
  have hM : Measurable fun p : Γ × Ξ ↦ Φ (c p.1) p.2 :=
    (measurable_from_prod_countable_right (f := fun q : C × Ξ ↦ Φ q.1 q.2) hΦ).comp
      ((hc.comp measurable_fst).prodMk measurable_snd)
  exact (hu.comp (measurable_fst.prodMk hM.fst)).prodMk hM.snd

/-- **One adaptive read from a source of independent draws: let the probability law $\tau$ on
$\Xi$ be a source of independent draws for probability laws $\nu_c$ on $X$ and read maps
$\Phi_c$, the kinds $c$ forming a countable type with measurable singletons. Let $\mu$ be a
probability law on a space $\Gamma$ of pasts, $c : \Gamma \to C$ a measurable choice of the kind
and $u : \Gamma \times X \to \Gamma'$ a measurable update. Then the image of $\mu \otimes \tau$
under $(\gamma, \xi) \mapsto (u(\gamma, x), \xi')$, with $(x, \xi') = \Phi_{c(\gamma)}(\xi)$, is
$\mu' \otimes \tau$, where $\mu'$ is the image under $u$ of the law of $(\gamma, x)$ with
$\gamma \sim \mu$ and $x \sim \nu_{c(\gamma)}$ given $\gamma$.**

Source: derived here. -/
theorem IsDrawSource.map_read {τ : Measure Ξ} [IsProbabilityMeasure τ] {ν : C → Measure X}
    [∀ c, IsProbabilityMeasure (ν c)] {Φ : C → Ξ → X × Ξ} (hs : IsDrawSource τ ν Φ)
    (μ : Measure Γ) [IsProbabilityMeasure μ] {c : Γ → C} (hc : Measurable c)
    {u : Γ × X → Γ'} (hu : Measurable u) :
    (μ.prod τ).map (fun p ↦ (u (p.1, (Φ (c p.1) p.2).1), (Φ (c p.1) p.2).2)) =
      ((μ ⊗ₘ (Kernel.ofFunOfCountable ν).comap c hc).map u).prod τ := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable ν) := ⟨fun i ↦ by
    change IsProbabilityMeasure (ν i); infer_instance⟩
  have hG := measurable_read hs.1 hc hu
  ext s hs'
  have hsec : ∀ a, MeasurableSet {z : X × Ξ | (u (a, z.1), z.2) ∈ s} := fun a ↦
    hs'.preimage ((hu.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  rw [Measure.map_apply hG hs', Measure.prod_apply (hG hs'), Measure.prod_apply hs',
    lintegral_map (measurable_measure_prodMk_left hs') hu,
    Measure.lintegral_compProd (f := fun x : Γ × X ↦ τ (Prod.mk (u x) ⁻¹' s))
      ((measurable_measure_prodMk_left hs').comp hu)]
  refine lintegral_congr fun a ↦ ?_
  rw [show Prod.mk a ⁻¹' ((fun p : Γ × Ξ ↦ (u (p.1, (Φ (c p.1) p.2).1), (Φ (c p.1) p.2).2)) ⁻¹' s)
      = Φ (c a) ⁻¹' {z | (u (a, z.1), z.2) ∈ s} from rfl,
    ← Measure.map_apply (hs.1 _) (hsec a), hs.2, Measure.prod_apply (hsec a)]
  rfl

end Read

/-! ### Sources -/

-- Under a product of probability measures, one coordinate and an injective reindexing that avoids
-- it are independent, with their laws.
private theorem map_eval_reindex_infinitePi {ι Y : Type*} [MeasurableSpace Y]
    {ν : ι → Measure Y} [∀ i, IsProbabilityMeasure (ν i)] {i₀ : ι} {f : ι → ι}
    (hf : Function.Injective f) (hi₀ : ∀ i, f i ≠ i₀) :
    (Measure.infinitePi ν).map (fun T ↦ (T i₀, fun i ↦ T (f i))) =
      (ν i₀).prod (Measure.infinitePi fun i ↦ ν (f i)) := by
  have hind := iIndepFun_infinitePi (X := fun _ (x : Y) ↦ x) (P := ν) fun _ ↦ measurable_id
  have hdis : Disjoint ({i₀} : Set ι) (Set.range f) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨i, hi⟩
    exact hi₀ i hi
  have h2 := hind.indepFun_set {i₀} (Set.range f) hdis fun i ↦ measurable_pi_apply i
  have hg₁ : Measurable fun y : ({i₀} : Set ι) → Y ↦ y ⟨i₀, rfl⟩ := measurable_pi_apply _
  have hg₂ : Measurable fun (y : Set.range f → Y) (i : ι) ↦ y ⟨f i, i, rfl⟩ :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  have h3 := h2.comp hg₁ hg₂
  rw [IndepFun.map_prod_eq_prod_map_map (measurable_pi_apply i₀).aemeasurable
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (f i)).aemeasurable h3]
  congr 1
  · exact Measure.infinitePi_map_eval ν i₀
  · exact Measure.map_infinitePi_infinitePi_of_inj hf

/-- **A table of independent entries is a source of independent draws: for kinds $c$ with decidable
equality and probability laws $\nu_c$ on $X$, the law on the tables $T : C \times \mathbb N \to X$
with independent entries, the entries of column $c$ of law $\nu_c$, is a source of independent draws
for the laws $\nu_c$, when column $c$ is read by taking its first entry $T(c, 0)$ and moving the
column up by one, $T'(c, n) = T(c, n + 1)$, the other columns unchanged.**

Source: derived here. -/
theorem isDrawSource_table [DecidableEq C] (ν : C → Measure X) [∀ c, IsProbabilityMeasure (ν c)] :
    IsDrawSource (Measure.infinitePi fun i : C × ℕ ↦ ν i.1) ν
      (fun c T ↦ (T (c, 0), fun i ↦ T (i.1, i.2 + if i.1 = c then 1 else 0))) := by
  refine ⟨fun c ↦ (measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _), fun c ↦ ?_⟩
  have hf : Function.Injective fun i : C × ℕ ↦
      ((i.1, i.2 + if i.1 = c then 1 else 0) : C × ℕ) := by
    rintro ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ hi
    simp only [Prod.mk.injEq] at hi
    obtain ⟨rfl, hm⟩ := hi
    simp only [Prod.mk.injEq, true_and]
    split_ifs at hm <;> omega
  have hi₀ : ∀ i : C × ℕ, ((i.1, i.2 + if i.1 = c then 1 else 0) : C × ℕ) ≠ (c, 0) := by
    rintro ⟨c', m⟩ hi
    simp only [Prod.mk.injEq] at hi
    obtain ⟨rfl, hm⟩ := hi
    simp at hm
  exact map_eval_reindex_infinitePi (ν := fun i : C × ℕ ↦ ν i.1) hf hi₀

/-- **A sequence of independent draws is a source of independent draws: for a probability law
$\nu$ on $X$, the law on the sequences $I : \mathbb N \to X$ with independent entries of law $\nu$
is a source of independent draws for the constant laws $\nu$, read by taking the first entry
$I(0)$ and moving the sequence up by one, $I'(m) = I(m + 1)$, for every kind.**

Source: derived here. -/
theorem isDrawSource_sequence (ν : Measure X) [IsProbabilityMeasure ν] :
    IsDrawSource (Measure.infinitePi fun _ : ℕ ↦ ν) (fun _ : C ↦ ν)
      (fun _ I ↦ (I 0, fun m ↦ I (m + 1))) :=
  ⟨fun _ ↦ (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _),
    fun _ ↦ map_eval_reindex_infinitePi (ν := fun _ : ℕ ↦ ν) (f := fun m ↦ m + 1)
      (fun _ _ h ↦ Nat.succ_injective h) fun m ↦ Nat.succ_ne_zero m⟩

/-- **A source with an independent second factor, read in the first factor: if the probability law
$\tau_1$ is a source of independent draws for laws $\nu_c$ and read maps $\Phi_c$, and $\tau_2$ is a
probability law on a space $Z$, then $\tau_1 \otimes \tau_2$ is a source of independent draws for
the laws $\nu_c$, when kind $c$ is read by applying $\Phi_c$ to the first factor and keeping the
second.**

Source: derived here. -/
theorem IsDrawSource.prod_left {Z : Type*} [MeasurableSpace Z] {τ₁ : Measure Ξ}
    [IsProbabilityMeasure τ₁] {ν : C → Measure X} [∀ c, IsProbabilityMeasure (ν c)]
    {Φ : C → Ξ → X × Ξ} (hs : IsDrawSource τ₁ ν Φ) (τ₂ : Measure Z) [IsProbabilityMeasure τ₂] :
    IsDrawSource (τ₁.prod τ₂) ν (fun c ω ↦ ((Φ c ω.1).1, ((Φ c ω.1).2, ω.2))) := by
  refine ⟨fun c ↦ ((hs.1 c).comp measurable_fst).fst.prodMk
    (((hs.1 c).comp measurable_fst).snd.prodMk measurable_snd), fun c ↦ ?_⟩
  have hG : Measurable fun ω : Ξ × Z ↦ ((Φ c ω.1).1, ((Φ c ω.1).2, ω.2)) :=
    ((hs.1 c).comp measurable_fst).fst.prodMk (((hs.1 c).comp measurable_fst).snd.prodMk
      measurable_snd)
  refine (Measure.prod_eq fun s t hs' ht ↦ ?_).symm
  rw [Measure.map_apply hG (hs'.prod ht), Measure.prod_apply_symm (hG (hs'.prod ht)),
    Measure.prod_apply_symm ht, ← lintegral_const_mul _ (measurable_measure_prodMk_right ht)]
  refine lintegral_congr fun b ↦ ?_
  rw [← Measure.prod_prod, ← hs.2 c,
    Measure.map_apply (hs.1 c) (hs'.prod (measurable_prodMk_right ht))]
  rfl

/-- **A source with an independent first factor, read in the second factor: if the probability law
$\tau_2$ is a source of independent draws for laws $\nu_c$ and read maps $\Phi_c$, and $\tau_1$ is a
probability law on a space $Z$, then $\tau_1 \otimes \tau_2$ is a source of independent draws for
the laws $\nu_c$, when kind $c$ is read by applying $\Phi_c$ to the second factor and keeping the
first.**

Source: derived here. -/
theorem IsDrawSource.prod_right {Z : Type*} [MeasurableSpace Z] {τ₂ : Measure Ξ}
    [IsProbabilityMeasure τ₂] {ν : C → Measure X} [∀ c, IsProbabilityMeasure (ν c)]
    {Φ : C → Ξ → X × Ξ} (hs : IsDrawSource τ₂ ν Φ) (τ₁ : Measure Z) [IsProbabilityMeasure τ₁] :
    IsDrawSource (τ₁.prod τ₂) ν (fun c ω ↦ ((Φ c ω.2).1, (ω.1, (Φ c ω.2).2))) := by
  refine ⟨fun c ↦ ((hs.1 c).comp measurable_snd).fst.prodMk
    (measurable_fst.prodMk ((hs.1 c).comp measurable_snd).snd), fun c ↦ ?_⟩
  have hG : Measurable fun ω : Z × Ξ ↦ ((Φ c ω.2).1, (ω.1, (Φ c ω.2).2)) :=
    ((hs.1 c).comp measurable_snd).fst.prodMk (measurable_fst.prodMk
      ((hs.1 c).comp measurable_snd).snd)
  refine (Measure.prod_eq fun s t hs' ht ↦ ?_).symm
  rw [Measure.map_apply hG (hs'.prod ht), Measure.prod_apply (hG (hs'.prod ht)),
    Measure.prod_apply ht, ← lintegral_const_mul _ (measurable_measure_prodMk_left ht)]
  refine lintegral_congr fun a ↦ ?_
  rw [← Measure.prod_prod, ← hs.2 c,
    Measure.map_apply (hs.1 c) (hs'.prod (measurable_prodMk_left ht))]
  rfl

end MathlibExt.Probability
