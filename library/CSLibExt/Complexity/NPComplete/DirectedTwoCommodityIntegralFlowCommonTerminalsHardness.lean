/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to DIRECTED TWO-COMMODITY INTEGRAL FLOW with common terminals and restricted arcs

`satDec_polyManyOneRed_directedTwoCommodityIntegralFlowCommonTerminals` composes the reduction
from SAT to DIRECTED TWO-COMMODITY INTEGRAL FLOW with a polynomial-time map to the variant in
which both commodities have the same source and the same sink and arcs can be restricted to one
commodity.

A bit string that does not decode as an instance maps to `((0, [], (0, 0, 0), (0, 0, 0)), [])`,
which is not well formed, because its terminals are not vertices. Malformed instances map to the
same fallback. For a well-formed instance with `sᵢ = tᵢ`, conservation elsewhere forces net inflow
zero, below `Rᵢ > 0`; this case also maps to the fallback.

For a well-formed instance with `n` vertices, `s₁ ≠ t₁` and `s₂ ≠ t₂`, the map adds six vertices:
the common source `n`, the common sink `n + 1`, and `a₁ = n + 2`, `b₁ = n + 4` for the first
commodity and `a₂ = n + 3`, `b₂ = n + 5` for the second. It adds the arcs `n → aᵢ`, `aᵢ → sᵢ`,
`tᵢ → bᵢ` and `bᵢ → n + 1` for `i = 1, 2`, each with the capacity `M = R₁ + R₂ + C`, where `C` is
the sum of all capacities, and it restricts the arcs `n → aᵢ` and `bᵢ → n + 1` to commodity `i`.
The requirements stay `R₁` and `R₂`.

Flows of the old instance give flows of the new instance (`forth`). Let `F` be the net inflow of
commodity `i` into `tᵢ`. Commodity `i` keeps its flow on the old arcs and sends `F` along
`n, aᵢ, sᵢ` and along `tᵢ, bᵢ, n + 1`. Then `F ≤ C ≤ M`, and conservation holds at `sᵢ` because
the net outflow from `sᵢ` is also `F` (`balance`).

Conversely, keep the values of flows of the new instance on the old arcs (`back`). The only arc
into `a₂` and the only arc out of `b₂` are restricted to the second commodity, so the first
commodity uses no arc at `a₂` or `b₂`. Its flow into the new sink therefore comes through `b₁`
from `t₁`, so its net inflow into `t₁` is at least `R₁`, and at the other old vertices except `s₁`
it uses no new arc. The same holds for the second commodity.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [ND38] DIRECTED TWO-COMMODITY INTEGRAL FLOW,
  p. 216, comment (not read; unverified).
* S. Even, A. Itai, and A. Shamir, "On the complexity of timetable and multicommodity flow
  problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048 (not read;
  unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

open Finset (range)
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Flows as functions on natural numbers -/

-- Conservation at every vertex below `N` other than `s` and `t`, and a net inflow of at least `R`
-- into `t`.
private def Routes (N s t R : ℕ) (φ : ℕ → ℕ → ℕ) : Prop :=
  (∀ v < N, v ≠ s → v ≠ t → ∑ u ∈ range N, φ u v = ∑ w ∈ range N, φ v w) ∧
    R + ∑ w ∈ range N, φ t w ≤ ∑ u ∈ range N, φ u t

private theorem sum6 (n : ℕ) (g : ℕ → ℕ) : ∑ u ∈ range (n + 6), g u =
    ∑ u ∈ range n, g u + g n + g (n + 1) + g (n + 2) + g (n + 3) + g (n + 4) + g (n + 5) := by
  simp only [Finset.sum_range_succ]

-- `(x, y)` is one of the eight pairs `(n, a)`, `(a, s)`, `(n, a')`, `(a', s')`, `(t, b)`,
-- `(b, n + 1)`, `(t', b')` and `(b', n + 1)`. For the map, these are the arcs that it adds, with
-- `a`, `b`, `s`, `t` for one commodity and `a'`, `b'`, `s'`, `t'` for the other.
private def Pairs (n a b a' b' s t s' t' x y : ℕ) : Prop :=
  n = x ∧ a = y ∨ a = x ∧ s = y ∨ n = x ∧ a' = y ∨ a' = x ∧ s' = y ∨ t = x ∧ b = y ∨
    b = x ∧ n + 1 = y ∨ t' = x ∧ b' = y ∨ b' = x ∧ n + 1 = y

private theorem sum_single {n s : ℕ} (hs : s < n) {g : ℕ → ℕ} (h : ∀ w < n, w ≠ s → g w = 0) :
    ∑ w ∈ range n, g w = g s :=
  Finset.sum_eq_single s (fun w hw hne => h w (Finset.mem_range.mp hw) hne)
    fun h' => absurd (Finset.mem_range.mpr hs) h'

private theorem sum_zero {n : ℕ} {g : ℕ → ℕ} (h : ∀ w < n, g w = 0) : ∑ w ∈ range n, g w = 0 :=
  Finset.sum_eq_zero fun w hw => h w (Finset.mem_range.mp hw)

private theorem sumS {n a b a' b' : ℕ} (hab : a = n + 2 ∧ b = n + 4 ∧ a' = n + 3 ∧ b' = n + 5 ∨
      a = n + 3 ∧ b = n + 5 ∧ a' = n + 2 ∧ b' = n + 4) (g : ℕ → ℕ) :
    ∑ u ∈ range (n + 6), g u = ∑ u ∈ range n, g u + g n + g (n + 1) + g a + g b + g a' + g b' := by
  rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rw [sum6] <;> ring

-- A flow of the new instance gives a flow of the old instance.
private theorem back {n s t R a b a' b' s' t' : ℕ} {C φ : ℕ → ℕ → ℕ}
    (hab : a = n + 2 ∧ b = n + 4 ∧ a' = n + 3 ∧ b' = n + 5 ∨
      a = n + 3 ∧ b = n + 5 ∧ a' = n + 2 ∧ b' = n + 4)
    (hs : s < n) (ht : t < n) (hs' : s' < n) (ht' : t' < n) (hst : s ≠ t)
    (hzero : ∀ x y, ¬(x < n ∧ y < n) → ¬Pairs n a b a' b' s t s' t' x y → C x y = 0)
    (hle : ∀ x < n + 6, ∀ y < n + 6, φ x y ≤ C x y)
    (hr : Routes (n + 6) n (n + 1) R φ) (h1 : φ n a' = 0) (h2 : φ b' (n + 1) = 0) :
    Routes n s t R φ := by
  obtain ⟨hc, hnet⟩ := hr
  have Z (x y : ℕ) (hx : x < n + 6) (hy : y < n + 6) (h : ¬(x < n ∧ y < n))
      (h' : ¬Pairs n a b a' b' s t s' t' x y) : φ x y = 0 :=
    Nat.le_zero.mp ((hle x hx y hy).trans (hzero x y h h').le)
  have S := sumS hab
  simp only [Pairs] at Z
  -- Nothing enters the other commodity's first vertex, so nothing leaves it.
  have hA : ∀ w < n + 6, φ a' w = 0 := by
    have h := hc a' (by omega) (by omega) (by omega)
    rw [S, S, sum_zero fun u hu => Z u a' (by omega) (by omega) (by omega) (by omega)] at h
    simp (disch := omega) only [Z, h1] at h
    simp only [add_zero] at h
    intro w hw
    by_cases hwn : w < n
    · exact Finset.sum_eq_zero_iff.mp h.symm w (Finset.mem_range.mpr hwn)
    · exact Z a' w (by omega) hw (by omega) (by omega)
  -- Nothing leaves the other commodity's last vertex, so nothing enters it.
  have hB : ∀ x < n + 6, φ x b' = 0 := by
    have h := hc b' (by omega) (by omega) (by omega)
    rw [S, S, sum_zero fun u hu => Z b' u (by omega) (by omega) (by omega) (by omega)] at h
    simp (disch := omega) only [Z, h2] at h
    simp only [add_zero] at h
    intro x hx
    by_cases hxn : x < n
    · exact Finset.sum_eq_zero_iff.mp h x (Finset.mem_range.mpr hxn)
    · exact Z x b' hx (by omega) (by omega) (by omega)
  -- The flow into the new sink comes from `b`, and the flow into `b` from `t`.
  have hT : R ≤ φ t b := by
    rw [S, S, sum_zero fun u hu => Z (n + 1) u (by omega) (by omega) (by omega) (by omega),
      sum_zero fun u hu => Z u (n + 1) (by omega) (by omega) (by omega) (by omega)] at hnet
    simp (disch := omega) only [Z, h2] at hnet
    have h := hc b (by omega) (by omega) (by omega)
    rw [S, S, sum_zero fun u hu => Z b u (by omega) (by omega) (by omega) (by omega),
      sum_single ht fun u hu hne => Z u b (by omega) (by omega) (by omega) (by omega)] at h
    simp (disch := omega) only [Z] at h
    omega
  refine ⟨fun v hv hvs hvt => ?_, ?_⟩
  · have h := hc v (by omega) (by omega) (by omega)
    rw [S, S] at h
    simp (disch := omega) only [Z, hA, hB] at h
    simpa only [add_zero] using h
  · have h := hc t (by omega) (by omega) (by omega)
    rw [S, S] at h
    simp (disch := omega) only [Z, hA, hB] at h
    simp only [add_zero] at h
    omega

-- In a flow, the inflows into `s` and `t` add up to the outflows from `s` and `t`.
private theorem balance {n s t R : ℕ} {φ : ℕ → ℕ → ℕ} (hs : s < n) (ht : t < n) (hst : s ≠ t)
    (hr : Routes n s t R φ) :
    ∑ u ∈ range n, φ u s + ∑ u ∈ range n, φ u t = ∑ w ∈ range n, φ s w + ∑ w ∈ range n, φ t w := by
  have htot : ∑ v ∈ range n, ∑ u ∈ range n, φ u v = ∑ v ∈ range n, ∑ w ∈ range n, φ v w :=
    Finset.sum_comm
  have hs' := Finset.mem_range.mpr hs
  have ht' : t ∈ (range n).erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_range.mpr ht⟩
  have e1 := Finset.add_sum_erase (range n) (fun v => ∑ u ∈ range n, φ u v) hs'
  have e2 := Finset.add_sum_erase ((range n).erase s) (fun v => ∑ u ∈ range n, φ u v) ht'
  have e3 := Finset.add_sum_erase (range n) (fun v => ∑ w ∈ range n, φ v w) hs'
  have e4 := Finset.add_sum_erase ((range n).erase s) (fun v => ∑ w ∈ range n, φ v w) ht'
  have hrest : ∑ v ∈ ((range n).erase s).erase t, ∑ u ∈ range n, φ u v =
      ∑ v ∈ ((range n).erase s).erase t, ∑ w ∈ range n, φ v w :=
    Finset.sum_congr rfl fun v hv => by
      simp only [Finset.mem_erase, Finset.mem_range] at hv
      exact hr.1 v hv.2.2 hv.2.1 hv.1
  omega

-- `φ` between two vertices below `n`. On the other pairs: `F` on the arcs of the paths `n, a, s`
-- and `t, b, n + 1`, and `0` elsewhere.
private def lift (n a b s t F : ℕ) (φ : ℕ → ℕ → ℕ) (x y : ℕ) : ℕ :=
  if x < n ∧ y < n then φ x y
  else if x = n ∧ y = a ∨ x = a ∧ y = s ∨ x = t ∧ y = b ∨ x = b ∧ y = n + 1 then F else 0

-- A flow of the old instance gives a flow of the new instance.
private theorem forth {n s t R a b a' b' : ℕ} {φ : ℕ → ℕ → ℕ}
    (hab : a = n + 2 ∧ b = n + 4 ∧ a' = n + 3 ∧ b' = n + 5 ∨
      a = n + 3 ∧ b = n + 5 ∧ a' = n + 2 ∧ b' = n + 4)
    (hs : s < n) (ht : t < n) (hst : s ≠ t) (hr : Routes n s t R φ) :
    Routes (n + 6) n (n + 1) R
      (lift n a b s t (∑ u ∈ range n, φ u t - ∑ w ∈ range n, φ t w) φ) := by
  have hb := balance hs ht hst hr
  have hnet := hr.2
  set F := ∑ u ∈ range n, φ u t - ∑ w ∈ range n, φ t w with hF
  have S := sumS hab
  have L1 (x y : ℕ) (hx : x < n) (hy : y < n) : lift n a b s t F φ x y = φ x y := by
    simp only [lift, hx, hy, and_self, ↓reduceIte]
  have L2 (x y : ℕ) (h : ¬(x < n ∧ y < n))
      (h' : x = n ∧ y = a ∨ x = a ∧ y = s ∨ x = t ∧ y = b ∨ x = b ∧ y = n + 1) :
      lift n a b s t F φ x y = F := by simp only [lift, h, h', ↓reduceIte]
  have L3 (x y : ℕ) (h : ¬(x < n ∧ y < n))
      (h' : ¬(x = n ∧ y = a ∨ x = a ∧ y = s ∨ x = t ∧ y = b ∨ x = b ∧ y = n + 1)) :
      lift n a b s t F φ x y = 0 := by simp only [lift, h, h', ↓reduceIte]
  have col (v : ℕ) (hv : v < n) : ∑ u ∈ range n, lift n a b s t F φ u v = ∑ u ∈ range n, φ u v :=
    Finset.sum_congr rfl fun u hu => L1 u v (Finset.mem_range.mp hu) hv
  have row (v : ℕ) (hv : v < n) : ∑ w ∈ range n, lift n a b s t F φ v w = ∑ w ∈ range n, φ v w :=
    Finset.sum_congr rfl fun w hw => L1 v w hv (Finset.mem_range.mp hw)
  have col0 (v : ℕ) (hv : n ≤ v) (hb : v ≠ b) : ∑ u ∈ range n, lift n a b s t F φ u v = 0 :=
    sum_zero fun u hu => L3 u v (by omega) (by omega)
  have row0 (v : ℕ) (hv : n ≤ v) (ha : v ≠ a) : ∑ w ∈ range n, lift n a b s t F φ v w = 0 :=
    sum_zero fun w hw => L3 v w (by omega) (by omega)
  refine ⟨fun v hv hvn hvT => ?_, ?_⟩
  · rw [S, S]
    by_cases hvl : v < n
    · rw [col v hvl, row v hvl]
      by_cases hvs : v = s
      · subst hvs
        simp (disch := omega) only [L2, L3]
        omega
      by_cases hvt : v = t
      · subst hvt
        simp (disch := omega) only [L2, L3]
        omega
      simp (disch := omega) only [L3]
      simpa only [add_zero] using hr.1 v hvl hvs hvt
    · have hv' : v = a ∨ v = b ∨ v = a' ∨ v = b' := by omega
      rcases hv' with rfl | rfl | rfl | rfl
      · rw [col0 v (by omega) (by omega), sum_single hs fun w hw hne => L3 v w (by omega) (by
          omega)]
        simp (disch := omega) only [L2, L3]
        omega
      · rw [row0 v (by omega) (by omega), sum_single ht fun u hu hne => L3 u v (by omega) (by
          omega)]
        simp (disch := omega) only [L2, L3]
        omega
      · rw [col0 v (by omega) (by omega), row0 v (by omega) (by omega)]
        simp (disch := omega) only [L3]
      · rw [col0 v (by omega) (by omega), row0 v (by omega) (by omega)]
        simp (disch := omega) only [L3]
  · rw [S, S, col0 (n + 1) (by omega) (by omega), row0 (n + 1) (by omega) (by omega)]
    simp (disch := omega) only [L2, L3]
    omega

/-! ### From the definitions to flows on natural numbers -/

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open DirectedTwoCommodityIntegralFlow
  (DirectedTwoCommodityIntegralFlowInstance arcs capacity CommodityFlow
    DirectedTwoCommodityIntegralFlowFeasible directedTwoCommodityIntegralFlowDec)

private def ext {N : ℕ} (f : Fin N → Fin N → ℕ) (x y : ℕ) : ℕ :=
  if h : x < N ∧ y < N then f ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

private theorem ext_fin {N : ℕ} (f : Fin N → Fin N → ℕ) (u v : Fin N) : ext f u v = f u v := by
  simp [ext]

private theorem cast_sum {N : ℕ} (g : ℕ → ℕ) :
    ∑ u : Fin N, (g u : ℝ) = ((∑ u ∈ range N, g u : ℕ) : ℝ) := by
  rw [Finset.sum_range, Nat.cast_sum]

private theorem routes_congr {N s t R : ℕ} (ht : t < N) {φ ψ : ℕ → ℕ → ℕ}
    (h : ∀ u < N, ∀ v < N, φ u v = ψ u v) (hr : Routes N s t R φ) : Routes N s t R ψ := by
  have col (v : ℕ) (hv : v < N) : ∑ u ∈ range N, φ u v = ∑ u ∈ range N, ψ u v :=
    Finset.sum_congr rfl fun u hu => h u (Finset.mem_range.mp hu) v hv
  have row (v : ℕ) (hv : v < N) : ∑ w ∈ range N, φ v w = ∑ w ∈ range N, ψ v w :=
    Finset.sum_congr rfl fun w hw => h v hv w (Finset.mem_range.mp hw)
  refine ⟨fun v hv hvs hvt => ?_, ?_⟩
  · rw [← col v hv, ← row v hv]
    exact hr.1 v hv hvs hvt
  · rw [← col t ht, ← row t ht]
    exact hr.2

private theorem commodityFlow_iff {j : DirectedTwoCommodityIntegralFlowInstance} {s t R : ℕ}
    (hs : s < j.1) (ht : t < j.1) (f : Fin j.1 → Fin j.1 → ℕ) :
    CommodityFlow j (s, t, R) f ↔ (∀ u v, f u v ≤ capacity j u v) ∧ Routes j.1 s t R (ext f) := by
  have hin (v : Fin j.1) : ∑ u, (f u v : ℝ) = ((∑ u ∈ range j.1, ext f u v : ℕ) : ℝ) := by
    rw [← cast_sum (fun u => ext f u v)]
    simp only [ext_fin]
  have hout (v : Fin j.1) : ∑ w, (f v w : ℝ) = ((∑ w ∈ range j.1, ext f v w : ℕ) : ℝ) := by
    rw [← cast_sum (fun w => ext f v w)]
    simp only [ext_fin]
  simp only [CommodityFlow, IsFeasibleFlow]
  constructor
  · intro h
    obtain ⟨_, _, h₁, hnet⟩ := h
    obtain ⟨_, hcap, hcons⟩ := h₁
    refine ⟨fun u v => by exact_mod_cast hcap u v, fun v hv hvs hvt => ?_, ?_⟩
    · have := hcons ⟨v, hv⟩ (fun h => hvs (congrArg Fin.val h)) (fun h => hvt (congrArg Fin.val h))
      rw [hin, hout] at this
      exact_mod_cast this
    · rw [hin ⟨t, ht⟩, hout ⟨t, ht⟩, le_sub_iff_add_le] at hnet
      exact_mod_cast hnet
  · rintro ⟨hcap, hr⟩
    obtain ⟨hcons, hnet⟩ := hr
    refine ⟨hs, ht, ⟨fun u v => by positivity, fun u v => by exact_mod_cast hcap u v,
      fun v hvs hvt => ?_⟩, ?_⟩
    · rw [hin, hout]
      exact_mod_cast hcons v v.isLt (fun h => hvs (Fin.ext h)) (fun h => hvt (Fin.ext h))
    · rw [hin ⟨t, ht⟩, hout ⟨t, ht⟩, le_sub_iff_add_le]
      exact_mod_cast hnet

-- Two flows in the sense of the definitions, with a condition `P` that depends only on their values
-- at pairs of vertices, exist exactly when two flows on natural numbers with the same capacities,
-- conservation, requirements and condition exist.
private theorem flows_iff (n : ℕ) (recs : List (ℕ × ℕ × ℕ)) (s₁ t₁ R₁ s₂ t₂ R₂ : ℕ)
    (h₁ : s₁ < n) (h₂ : t₁ < n) (h₃ : s₂ < n) (h₄ : t₂ < n)
    (P : (ℕ → ℕ → ℕ) → (ℕ → ℕ → ℕ) → Prop)
    (hP : ∀ φ₁ φ₂ ψ₁ ψ₂ : ℕ → ℕ → ℕ, (∀ u < n, ∀ v < n, φ₁ u v = ψ₁ u v ∧ φ₂ u v = ψ₂ u v) →
      P φ₁ φ₂ → P ψ₁ ψ₂) :
    (∃ f₁ f₂ : Fin n → Fin n → ℕ,
      (∀ u v, f₁ u v + f₂ u v ≤ capacity (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) u v) ∧
        CommodityFlow (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) (s₁, t₁, R₁) f₁ ∧
        CommodityFlow (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) (s₂, t₂, R₂) f₂ ∧ P (ext f₁) (ext f₂)) ↔
      ∃ φ₁ φ₂ : ℕ → ℕ → ℕ,
        (∀ u < n, ∀ v < n,
          φ₁ u v + φ₂ u v ≤ capacity (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) u v) ∧
        Routes n s₁ t₁ R₁ φ₁ ∧ Routes n s₂ t₂ R₂ φ₂ ∧ P φ₁ φ₂ := by
  constructor
  · rintro ⟨f₁, f₂, hcap, hf₁, hf₂, hp⟩
    rw [commodityFlow_iff h₁ h₂] at hf₁
    rw [commodityFlow_iff h₃ h₄] at hf₂
    refine ⟨ext f₁, ext f₂, fun u hu v hv => ?_, hf₁.2, hf₂.2, hp⟩
    have := hcap ⟨u, hu⟩ ⟨v, hv⟩
    simpa [ext, hu, hv] using this
  · rintro ⟨φ₁, φ₂, hcap, hr₁, hr₂, hp⟩
    have agree (φ : ℕ → ℕ → ℕ) (u : ℕ) (hu : u < n) (v : ℕ) (hv : v < n) :
        φ u v = ext (fun x y : Fin n => φ x y) u v := by
      simp [ext, hu, hv]
    refine ⟨fun x y => φ₁ x y, fun x y => φ₂ x y, fun u v => hcap u u.isLt v v.isLt, ?_, ?_,
      hP _ _ _ _ (fun u hu v hv => ⟨agree φ₁ u hu v hv, agree φ₂ u hu v hv⟩) hp⟩
    · rw [commodityFlow_iff h₁ h₂]
      exact ⟨fun u v => (Nat.le_add_right _ _).trans (hcap u u.isLt v v.isLt),
        routes_congr h₂ (agree φ₁) hr₁⟩
    · rw [commodityFlow_iff h₃ h₄]
      exact ⟨fun u v => (Nat.le_add_left _ _).trans (hcap u u.isLt v v.isLt),
        routes_congr h₄ (agree φ₂) hr₂⟩

/-! ### The map on instances -/

-- The capacity of the new arcs: the two requirements plus the sum of all capacities.
private def big (i : DirectedTwoCommodityIntegralFlowInstance) : ℕ :=
  i.2.2.1.2.2 + i.2.2.2.2.2 + (i.2.1.map fun a => a.2.2).sum

-- The eight new arcs, each with capacity `M`. Their new vertices are `n` (source), `n + 1` (sink),
-- `n + 2` and `n + 4` (first commodity), and `n + 3` and `n + 5` (second commodity).
private def gadgetOf (n s₁ t₁ s₂ t₂ M : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(n, n + 2, M), (n + 2, s₁, M), (n, n + 3, M), (n + 3, s₂, M), (t₁, n + 4, M),
    (n + 4, n + 1, M), (t₂, n + 5, M), (n + 5, n + 1, M)]

private def gadget (i : DirectedTwoCommodityIntegralFlowInstance) : List (ℕ × ℕ × ℕ) :=
  gadgetOf i.1 i.2.2.1.1 i.2.2.1.2.1 i.2.2.2.1 i.2.2.2.2.1 (big i)

private def restrictions (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(n, n + 2, 1), (n, n + 3, 2), (n + 4, n + 1, 1), (n + 5, n + 1, 2)]

-- The instance is well formed and each commodity has two different terminals.
private def ready (i : DirectedTwoCommodityIntegralFlowInstance) : Bool :=
  decide ((arcs i).dedup = arcs i) &&
    (arcs i).all (fun a => decide (a.1 < i.1) && decide (a.2 < i.1) && !decide (a.1 = a.2)) &&
    i.2.1.all (fun a => decide (0 < a.2.2)) &&
    (decide (i.2.2.1.1 < i.1) && decide (i.2.2.1.2.1 < i.1) && decide (0 < i.2.2.1.2.2)) &&
    (decide (i.2.2.2.1 < i.1) && decide (i.2.2.2.2.1 < i.1) && decide (0 < i.2.2.2.2.2)) &&
    !decide (i.2.2.1.1 = i.2.2.1.2.1) && !decide (i.2.2.2.1 = i.2.2.2.2.1)

private def convert (i : DirectedTwoCommodityIntegralFlowInstance) :
    DirectedTwoCommodityIntegralFlowCommonTerminalsInstance :=
  if ready i = true then
    ((i.1 + 6, i.2.1 ++ gadget i, (i.1, i.1 + 1, i.2.2.1.2.2), (i.1, i.1 + 1, i.2.2.2.2.2)),
      restrictions i.1)
  else ((0, [], (0, 0, 0), (0, 0, 0)), [])

private theorem ready_iff {i : DirectedTwoCommodityIntegralFlowInstance} : ready i = true ↔
    DirectedTwoCommodityIntegralFlow.WellFormed i ∧ i.2.2.1.1 ≠ i.2.2.1.2.1 ∧
      i.2.2.2.1 ≠ i.2.2.2.2.1 := by
  simp [ready, DirectedTwoCommodityIntegralFlow.WellFormed, List.dedup_eq_self, and_assoc]

/-! ### Capacities -/

private theorem capacity_eq (j : DirectedTwoCommodityIntegralFlowInstance) (u v : ℕ) :
    capacity j u v = ((j.2.1.find? fun a => a.1 = u ∧ a.2.1 = v).map fun a => a.2.2).getD 0 :=
  rfl

private theorem find_none {l : List (ℕ × ℕ × ℕ)} {u v : ℕ} (h : ∀ a ∈ l, ¬(a.1 = u ∧ a.2.1 = v)) :
    (l.find? fun a => a.1 = u ∧ a.2.1 = v) = none :=
  List.find?_eq_none.mpr fun a ha => by simpa using h a ha

-- On a list in which every capacity is `M`, the capacity of a pair is `M` if the list has a record
-- for it, and `0` otherwise.
private theorem find_const {l : List (ℕ × ℕ × ℕ)} {M u v : ℕ} (hM : ∀ a ∈ l, a.2.2 = M) :
    ((l.find? fun a => a.1 = u ∧ a.2.1 = v).map fun a => a.2.2).getD 0 =
      if ∃ a ∈ l, a.1 = u ∧ a.2.1 = v then M else 0 := by
  split_ifs with h
  · obtain ⟨a, ha, hp⟩ := h
    cases hf : l.find? fun a => a.1 = u ∧ a.2.1 = v with
    | none => exact absurd hf (by rw [List.find?_eq_none]; push Not; exact ⟨a, ha, by simpa using
        hp⟩)
    | some b => simpa using hM b (List.mem_of_find?_eq_some hf)
  · push Not at h
    rw [find_none fun a ha hp => h a ha hp.1 hp.2]
    rfl

-- The total capacity into one vertex is at most the sum of all capacities.
private theorem sum_capacity_le (n : ℕ) (l : List (ℕ × ℕ × ℕ)) (t : ℕ) :
    ∑ u ∈ range n, ((l.find? fun a => a.1 = u ∧ a.2.1 = t).map fun a => a.2.2).getD 0 ≤
      (l.map fun a => a.2.2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hle (u : ℕ) : ((((a :: l).find? fun a => a.1 = u ∧ a.2.1 = t).map fun a => a.2.2).getD 0) ≤
        (if a.1 = u then a.2.2 else 0) +
          ((l.find? fun a => a.1 = u ∧ a.2.1 = t).map fun a => a.2.2).getD 0 := by
      rw [List.find?_cons]
      by_cases h : a.1 = u ∧ a.2.1 = t
      · simp [h]
      · simp only [h, decide_false]
        omega
    calc _ ≤ ∑ u ∈ range n, ((if a.1 = u then a.2.2 else 0) +
            ((l.find? fun a => a.1 = u ∧ a.2.1 = t).map fun a => a.2.2).getD 0) :=
          Finset.sum_le_sum fun u _ => hle u
      _ ≤ a.2.2 + (l.map fun a => a.2.2).sum := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          refine Nat.add_le_add ?_ ih
          split_ifs <;> omega
      _ = _ := by simp

private theorem gadget_iff (n s₁ t₁ s₂ t₂ M x y : ℕ) :
    (∃ a ∈ gadgetOf n s₁ t₁ s₂ t₂ M, a.1 = x ∧ a.2.1 = y) ↔
      Pairs n (n + 2) (n + 4) (n + 3) (n + 5) s₁ t₁ s₂ t₂ x y := by
  simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Pairs]

private theorem big_pos {i : DirectedTwoCommodityIntegralFlowInstance} (h : 0 < i.2.2.1.2.2) :
    0 < big i := by
  unfold big
  omega

section Converted

variable {n s₁ t₁ R₁ s₂ t₂ R₂ : ℕ} {recs : List (ℕ × ℕ × ℕ)}
  (hrange : ∀ a ∈ recs, a.1 < n ∧ a.2.1 < n)

include hrange

omit hrange in
private theorem cap_old {x y : ℕ} (hx : x < n) (hy : y < n) :
    capacity (n + 6, recs ++ gadgetOf n s₁ t₁ s₂ t₂ (big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂))),
        (n, n + 1, R₁),
      (n, n + 1, R₂)) x y = capacity (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) x y := by
  rw [capacity_eq, capacity_eq, List.find?_append,
    find_none (l := gadgetOf n s₁ t₁ s₂ t₂ (big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)))),
        Option.or_none]
  intro a ha hp
  simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hp <;> omega

private theorem cap_new {x y : ℕ} (h : ¬(x < n ∧ y < n)) :
    capacity (n + 6, recs ++ gadgetOf n s₁ t₁ s₂ t₂ (big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂))),
        (n, n + 1, R₁),
      (n, n + 1, R₂)) x y =
      if ∃ a ∈ gadgetOf n s₁ t₁ s₂ t₂ (big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂))), a.1 = x ∧ a.2.1
          = y then
        big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) else 0 := by
  rw [capacity_eq, List.find?_append, find_none (l := recs), Option.none_or, find_const]
  · intro a ha
    simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro a ha hp
    have := hrange a ha
    omega

end Converted

-- A commodity with equal terminals has net inflow `0` into its sink, so no positive requirement can
-- be met.
private theorem not_routes {n t R : ℕ} {φ : ℕ → ℕ → ℕ} (ht : t < n) (hR : 0 < R) :
    ¬Routes n t t R φ := by
  intro hr
  have htot : ∑ v ∈ range n, ∑ u ∈ range n, φ u v = ∑ v ∈ range n, ∑ w ∈ range n, φ v w :=
    Finset.sum_comm
  have ht' := Finset.mem_range.mpr ht
  have e1 := Finset.add_sum_erase (range n) (fun v => ∑ u ∈ range n, φ u v) ht'
  have e2 := Finset.add_sum_erase (range n) (fun v => ∑ w ∈ range n, φ v w) ht'
  have hrest : ∑ v ∈ (range n).erase t, ∑ u ∈ range n, φ u v =
      ∑ v ∈ (range n).erase t, ∑ w ∈ range n, φ v w :=
    Finset.sum_congr rfl fun v hv => by
      simp only [Finset.mem_erase, Finset.mem_range] at hv
      exact hr.1 v hv.2 hv.1 hv.1
  have := hr.2
  omega

private theorem restrict_iff {N : ℕ} (f₁ f₂ : Fin N → Fin N → ℕ) (l : List (ℕ × ℕ × ℕ))
    (hl : ∀ r ∈ l, r.1 < N ∧ r.2.1 < N) :
    (∀ r ∈ l, ∀ u v : Fin N, (u : ℕ) = r.1 → (v : ℕ) = r.2.1 →
      (r.2.2 = 1 → f₂ u v = 0) ∧ (r.2.2 = 2 → f₁ u v = 0)) ↔
      ∀ r ∈ l, (r.2.2 = 1 → ext f₂ r.1 r.2.1 = 0) ∧ (r.2.2 = 2 → ext f₁ r.1 r.2.1 = 0) := by
  refine forall₂_congr fun r hr => ?_
  obtain ⟨h1, h2⟩ := hl r hr
  constructor
  · intro h
    simpa [ext, h1, h2] using h ⟨r.1, h1⟩ ⟨r.2.1, h2⟩ rfl rfl
  · intro h u v hu hv
    have e (f : Fin N → Fin N → ℕ) : ext f r.1 r.2.1 = f u v := by rw [← hu, ← hv, ext_fin]
    rw [e, e] at h
    exact h

private theorem feasible_convert {i : DirectedTwoCommodityIntegralFlowInstance} (h : ready i =
    true) :
    DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible (convert i) ↔
      DirectedTwoCommodityIntegralFlowFeasible i := by
  obtain ⟨n, recs, ⟨s₁, t₁, R₁⟩, ⟨s₂, t₂, R₂⟩⟩ := i
  have hw := ready_iff.mp h
  rw [convert, ite_eq_left h]
  dsimp only [gadget]
  obtain ⟨⟨⟨-, harcs⟩, -, ⟨hs₁, ht₁, hR₁⟩, ⟨hs₂, ht₂, hR₂⟩⟩, hst₁, hst₂⟩ := hw
  dsimp only at hs₁ ht₁ hR₁ hs₂ ht₂ hR₂ hst₁ hst₂
  have hrange : ∀ a ∈ recs, a.1 < n ∧ a.2.1 < n := fun a ha => by
    have := harcs (a.1, a.2.1) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    exact ⟨this.1, this.2.1⟩
  have hl : ∀ r ∈ restrictions n, r.1 < n + 6 ∧ r.2.1 < n + 6 := by
    simp only [restrictions, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> simp only <;> omega
  have eNew := flows_iff (n + 6) (recs ++ gadgetOf n s₁ t₁ s₂ t₂ (big (n, recs, (s₁, t₁, R₁), (s₂,
      t₂, R₂))))
    n (n + 1) R₁ n (n + 1) R₂ (by omega) (by omega) (by omega) (by omega)
    (fun φ₁ φ₂ => ∀ r ∈ restrictions n, (r.2.2 = 1 → φ₂ r.1 r.2.1 = 0) ∧
      (r.2.2 = 2 → φ₁ r.1 r.2.1 = 0))
    (fun φ₁ φ₂ ψ₁ ψ₂ he hp r hr => by
      obtain ⟨h1, h2⟩ := hl r hr
      rw [← (he _ h1 _ h2).1, ← (he _ h1 _ h2).2]
      exact hp r hr)
  have eOld := flows_iff n recs s₁ t₁ R₁ s₂ t₂ R₂ hs₁ ht₁ hs₂ ht₂ (fun _ _ => True)
    fun _ _ _ _ _ _ => trivial
  have hF : DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible
      ((n + 6, recs ++ gadgetOf n s₁ t₁ s₂ t₂ (big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂))), (n, n +
          1, R₁),
        (n, n + 1, R₂)), restrictions n) ↔ _ :=
    (exists_congr fun f₁ => exists_congr fun f₂ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => restrict_iff f₁ f₂ _ hl).trans eNew
  have hG : DirectedTwoCommodityIntegralFlowFeasible (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) ↔ _ :=
    (exists_congr fun f₁ => exists_congr fun f₂ => and_congr_right fun _ =>
      and_congr_right fun _ => (iff_of_eq (and_true _)).symm).trans eOld
  rw [hF, hG]
  have hz₁ (x y : ℕ) (h : ¬(x < n ∧ y < n))
      (h' : ¬Pairs n (n + 2) (n + 4) (n + 3) (n + 5) s₁ t₁ s₂ t₂ x y) :
      capacity (n + 6, recs ++ gadgetOf n s₁ t₁ s₂ t₂ (big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂))),
          (n, n + 1, R₁),
        (n, n + 1, R₂)) x y = 0 := by
    rw [cap_new hrange h, ite_eq_right (by rwa [gadget_iff])]
  have hz₂ (x y : ℕ) (h : ¬(x < n ∧ y < n))
      (h' : ¬Pairs n (n + 3) (n + 5) (n + 2) (n + 4) s₂ t₂ s₁ t₁ x y) :
      capacity (n + 6, recs ++ gadgetOf n s₁ t₁ s₂ t₂ (big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂))),
          (n, n + 1, R₁),
        (n, n + 1, R₂)) x y = 0 :=
    hz₁ x y h fun h'' => h' (by
      unfold Pairs at h'' ⊢
      rcases h'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  have mem (r : ℕ × ℕ × ℕ) (hr : r = (n, n + 2, 1) ∨ r = (n, n + 3, 2) ∨ r = (n + 4, n + 1, 1) ∨
      r = (n + 5, n + 1, 2)) : r ∈ restrictions n := by
    simp only [restrictions, List.mem_cons, List.not_mem_nil, or_false]
    exact hr
  constructor
  · rintro ⟨ψ₁, ψ₂, hcap, hr₁, hr₂, hp⟩
    have r1 := (hp _ (mem _ (.inl rfl))).1 rfl
    have r2 := (hp _ (mem _ (.inr (.inl rfl)))).2 rfl
    have r3 := (hp _ (mem _ (.inr (.inr (.inl rfl))))).1 rfl
    have r4 := (hp _ (mem _ (.inr (.inr (.inr rfl))))).2 rfl
    dsimp only at r1 r2 r3 r4
    refine ⟨ψ₁, ψ₂, fun u hu v hv => ?_, ?_, ?_, trivial⟩
    · rw [← cap_old hu hv]
      exact hcap u (by omega) v (by omega)
    · exact back (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hs₁ ht₁ hs₂ ht₂ hst₁ hz₁
        (fun x hx y hy => (Nat.le_add_right _ _).trans (hcap x hx y hy)) hr₁ r2 r4
    · exact back (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hs₂ ht₂ hs₁ ht₁ hst₂ hz₂
        (fun x hx y hy => (Nat.le_add_left _ _).trans (hcap x hx y hy)) hr₂ r1 r3
  · rintro ⟨φ₁, φ₂, hcap, hr₁, hr₂, -⟩
    have bound (φ : ℕ → ℕ → ℕ) (t : ℕ)
        (hφ : ∀ u < n, φ u t ≤ capacity (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) u t) :
        ∑ u ∈ range n, φ u t - ∑ w ∈ range n, φ t w ≤
          big (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂)) := by
      have h1 : ∑ u ∈ range n, φ u t ≤ (recs.map fun a => a.2.2).sum :=
        (Finset.sum_le_sum fun u hu => hφ u (Finset.mem_range.mp hu)).trans
          (sum_capacity_le n recs t)
      simp only [big]
      omega
    have b₁ := bound φ₁ t₁ fun u hu => (Nat.le_add_right _ _).trans (hcap u hu t₁ ht₁)
    have b₂ := bound φ₂ t₂ fun u hu => (Nat.le_add_left _ _).trans (hcap u hu t₂ ht₂)
    refine ⟨_, _, fun x hx y hy => ?_, forth (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hs₁ ht₁ hst₁ hr₁,
      forth (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hs₂ ht₂ hst₂ hr₂, ?_⟩
    · by_cases hxy : x < n ∧ y < n
      · rw [cap_old hxy.1 hxy.2]
        simp only [lift, hxy, and_self, ↓reduceIte]
        exact hcap x hxy.1 y hxy.2
      · unfold lift
        rw [ite_eq_right hxy, ite_eq_right hxy]
        by_cases ho₁ : x = n ∧ y = n + 2 ∨ x = n + 2 ∧ y = s₁ ∨ x = t₁ ∧ y = n + 4 ∨ x = n + 4 ∧ y
            = n + 1
        · have ho₂ : ¬(x = n ∧ y = n + 3 ∨ x = n + 3 ∧ y = s₂ ∨ x = t₂ ∧ y = n + 5 ∨ x = n + 5 ∧ y
            = n + 1) := by omega
          have hP : Pairs n (n + 2) (n + 4) (n + 3) (n + 5) s₁ t₁ s₂ t₂ x y := by
            unfold Pairs
            rcases ho₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          rw [ite_eq_left ho₁, ite_eq_right ho₂, cap_new hrange hxy,
            ite_eq_left ((gadget_iff _ _ _ _ _ _ _ _).mpr hP)]
          omega
        · rw [ite_eq_right ho₁]
          by_cases ho₂ : x = n ∧ y = n + 3 ∨ x = n + 3 ∧ y = s₂ ∨ x = t₂ ∧ y = n + 5 ∨ x = n + 5 ∧
              y = n + 1
          · have hP : Pairs n (n + 2) (n + 4) (n + 3) (n + 5) s₁ t₁ s₂ t₂ x y := by
              unfold Pairs
              rcases ho₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            rw [ite_eq_left ho₂, cap_new hrange hxy,
              ite_eq_left ((gadget_iff _ _ _ _ _ _ _ _).mpr hP)]
            omega
          · rw [ite_eq_right ho₂]
            omega
    · intro r hr
      simp only [restrictions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> refine ⟨fun hk => ?_, fun hk => ?_⟩ <;>
        simp only at hk <;> (unfold lift; dsimp only; split_ifs <;> omega)
private theorem wellFormed_convert {i : DirectedTwoCommodityIntegralFlowInstance}
    (h : ready i = true) : WellFormed (convert i) := by
  obtain ⟨n, recs, ⟨s₁, t₁, R₁⟩, ⟨s₂, t₂, R₂⟩⟩ := i
  have hw := ready_iff.mp h
  rw [convert, ite_eq_left h]
  unfold WellFormed DirectedTwoCommodityIntegralFlow.WellFormed
  dsimp only [gadget]
  obtain ⟨⟨⟨hnd, harcs⟩, hpos, ⟨hs₁, ht₁, hR₁⟩, ⟨hs₂, ht₂, hR₂⟩⟩, hst₁, hst₂⟩ := hw
  dsimp only at hs₁ ht₁ hR₁ hs₂ ht₂ hR₂ hst₁ hst₂ hnd harcs hpos
  have hb := big_pos (i := (n, recs, (s₁, t₁, R₁), (s₂, t₂, R₂))) hR₁
  refine ⟨⟨⟨?_, ?_⟩, ?_, ⟨by omega, by omega, hR₁⟩, ⟨by omega, by omega, hR₂⟩⟩, rfl, rfl, ?_, ?_⟩
  · simp only [arcs, List.map_append] at hnd ⊢
    refine List.nodup_append.mpr ⟨hnd, ?_, ?_⟩
    · simp only [gadgetOf, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_nil, true_and, and_true,
        not_false_eq_true]
      omega
    · intro a ha b hb' hab
      subst hab
      have := harcs a (by simpa [arcs] using ha)
      simp only [gadgetOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hb'
      rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at this <;> omega
  · intro a ha
    simp only [arcs, List.map_append, List.mem_append] at ha
    rcases ha with ha | ha
    · have := harcs a (by simpa [arcs] using ha)
      omega
    · simp only [gadgetOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hpos a ha
    · simp only [gadgetOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hb
  · simp only [restrictions, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_nil, true_and, and_true,
      not_false_eq_true]
    omega
  · intro r hr
    simp only [restrictions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [arcs, gadgetOf]

private theorem convert_correct (i : DirectedTwoCommodityIntegralFlowInstance) :
    (DirectedTwoCommodityIntegralFlow.WellFormed i ∧ DirectedTwoCommodityIntegralFlowFeasible i) ↔
      (WellFormed (convert i) ∧ DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible (convert
          i)) := by
  by_cases h : ready i = true
  · rw [feasible_convert h, and_iff_right (wellFormed_convert h)]
    exact and_iff_right (ready_iff.mp h).1
  · rw [convert, ite_eq_right h]
    refine iff_of_false (fun ⟨hw, hf⟩ => h (ready_iff.mpr ⟨hw, ?_, ?_⟩)) fun hc => ?_
    · obtain ⟨n, recs, ⟨s₁, t₁, R₁⟩, ⟨s₂, t₂, R₂⟩⟩ := i
      obtain ⟨-, -, ⟨hs₁, ht₁, hR₁⟩, -⟩ := hw
      rintro (rfl : s₁ = t₁)
      obtain ⟨f₁, -, -, hf₁, -⟩ := hf
      exact not_routes ht₁ hR₁ ((commodityFlow_iff hs₁ ht₁ f₁).mp hf₁).2
    · obtain ⟨n, recs, ⟨s₁, t₁, R₁⟩, ⟨s₂, t₂, R₂⟩⟩ := i
      obtain ⟨-, -, -, ⟨hs₂, ht₂, hR₂⟩⟩ := hw
      rintro (rfl : s₂ = t₂)
      obtain ⟨-, f₂, -, -, hf₂⟩ := hf
      exact not_routes ht₂ hR₂ ((commodityFlow_iff hs₂ ht₂ f₂).mp hf₂).2
    · exact absurd hc.1.1.2.2.1.1 (Nat.lt_irrefl 0)

/-! ### Polynomial time -/

private theorem polyConvert : PolyRaw convert := by
  have hready : PolyRaw ready := by
    unfold ready arcs
    fun_prop
  have hsum : PolyRaw fun i : DirectedTwoCommodityIntegralFlowInstance =>
      (i.2.1.map fun a => a.2.2).sum := by
    have h : PolyRaw fun i : DirectedTwoCommodityIntegralFlowInstance =>
        i.2.1.map fun a => a.2.2 := by fun_prop
    exact h.comp PolyRaw.sum
  have hbig : PolyRaw big := by
    unfold big
    fun_prop
  have hmain : PolyRaw fun i : DirectedTwoCommodityIntegralFlowInstance =>
      ((i.1 + 6, i.2.1 ++ gadget i, (i.1, i.1 + 1, i.2.2.1.2.2), (i.1, i.1 + 1, i.2.2.2.2.2)),
        restrictions i.1) := by
    unfold gadget gadgetOf restrictions
    fun_prop
  exact PolyRaw.ite hready hmain (.const _)

private theorem reduction : Cslib.Complexity.PolyManyOneRed directedTwoCommodityIntegralFlowDec
    directedTwoCommodityIntegralFlowCommonTerminalsDec := by
  have hp := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat
          (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
        (polyCanonical_prod
          (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
              polyCanonical_nat))
          (polyCanonical_prod polyCanonical_nat
            (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
        (polyDecodable_prod
          (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
              polyDecodable_nat))
          (polyDecodable_prod polyDecodable_nat
            (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
    polyConvert ((0, [], (0, 0, 0), (0, 0, 0)), [])
  refine ⟨_, hp.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hdec (j : DirectedTwoCommodityIntegralFlowCommonTerminalsInstance) :
      directedTwoCommodityIntegralFlowCommonTerminalsDec (bitEncode j) = true ↔
        WellFormed j ∧ DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible j := by
    simp [directedTwoCommodityIntegralFlowCommonTerminalsDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, hdec]
  unfold directedTwoCommodityIntegralFlowDec
  cases bitDecode (α := DirectedTwoCommodityIntegralFlowInstance) x with
  | none => simp [WellFormed, DirectedTwoCommodityIntegralFlow.WellFormed]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact convert_correct i

/-- **SAT reduces to DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and
commodity-restricted arcs.** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND38], comment; Even, Itai, and
Shamir (1976). -/
public theorem satDec_polyManyOneRed_directedTwoCommodityIntegralFlowCommonTerminals :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedTwoCommodityIntegralFlowCommonTerminalsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    DirectedTwoCommodityIntegralFlow.satDec_polyManyOneRed_directedTwoCommodityIntegralFlow
    reduction

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals
