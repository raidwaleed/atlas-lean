/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.FramedCNF.Block
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
public import CSLibExt.Computability.Complexity.PolynomialEncoding.NormalizeRun
public import CSLibExt.Computability.CookLevin
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.TuringMachine.BitOps
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# DOMINATING SET is in NP

A certificate for an instance `(n, E, K)` gives every edge `(u, v)` of `E`, in order, a pair
`(a, b)`: the colors of `u` and `v`. In the intended certificate a vertex of the dominating set
`S` has itself as color, and a vertex outside `S` has a neighbor in `S` as color. The check
`Verification.ok` asks that there are as many color pairs as edges; that every edge has distinct
endpoints below `n`, gives `v` the color `v` when it gives `u` the color `v`, and gives `u` the
color `u` when it gives `v` the color `u`; that every two edges are neither equal nor reversed
and give equal endpoints equal colors (the check `GraphColoring.Verification.allPairs` of the
GRAPH COLORING verifier); and that `n ≤ K + T`, where `T` counts the links, the edges at which an
endpoint has the other endpoint as color. The vertex count and the bound are only compared, never
unrolled, so the certificate stays small when `n` is large and most vertices are isolated.

* `Verification.sound` and `Verification.complete`: a passing certificate gives a well-formed
  instance and a dominating set of at most `K` vertices (the vertices below `n` that are not the
  linked endpoint of a link), and a well-formed instance with such a set has a passing
  certificate whose colors are endpoints of edges.
* `Verification.dominatingSetDec_iff`: DOMINATING SET accepts `x` exactly when some witness of
  length at most `15 (|x| + 1)²` passes `Verification.dsCheck`, the check on bit strings.
* `Verification.isPolyTime_dsCheck`: the check on bit strings is polynomial-time. The check on
  decoded values is a list program, a raw polynomial-time map (`PolyRaw`), and `PolyRaw.decodeElim`
  decodes the instance and the witness.
* `dominatingSet_mem_NP`: DOMINATING SET is in NP.

The records, the checks `GraphColoring.Verification.pairOk` and
`GraphColoring.Verification.allPairs` and the witness bound
`GraphColoring.Verification.witnessBound` are those of
`CSLibExt.Complexity.NPComplete.GraphColoring.Membership`.
-/

@[expose] public section

/-!
## DOMINATING SET: a sparse certificate check

A certificate for an instance `(n, E, K)` gives the `j`-th edge `(u, v)` of `E` the colors
`(a, b)` of its endpoints. Writing `r = (u, v, a, b)` for the records, the check `ok` asks that
there are as many color pairs as edges; that every record has `u, v < n` and `u ≠ v`, gives `v`
the color `v` when it gives `u` the color `v`, and gives `u` the color `u` when it gives `v` the
color `u` (`single`); that every two records at different positions satisfy
`GraphColoring.Verification.pairOk` (they are not the same edge, not reversed edges, and equal
endpoints get equal colors); and that `n ≤ K + T`, where `T` counts the link records, those with
`a = v` or `b = u` (`link`).

* `sound`: a passing certificate gives a well-formed instance and a dominating set of at most
  `K` vertices, the vertices below `n` other than the linked endpoints (`linked`) of the link
  records. A linked endpoint has the other endpoint of its record as color, and that vertex has
  itself as color, so it is not a linked endpoint; distinct link records have distinct linked
  endpoints.
* `complete`: a well-formed instance with a dominating set `S` of at most `K` vertices has a
  passing certificate, in which a vertex of `S` has itself as color and a vertex outside `S` a
  neighbor in `S`. Every vertex outside `S` is the linked endpoint of the record of the edge to
  that neighbor, so `T` is at least `n - |S|`.
* `dominatingSetDec_iff`: DOMINATING SET accepts `x` exactly when some witness of length at most
  `15 (|x| + 1)²` passes `dsCheck`, the check on decoded bit strings.
* `dominatingSetDec_mem_NP_of_isPolyTime`: membership in NP follows from polynomial-time
  computability of `dsCheck`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Rec recs pairOk allPairs pairOk_iff allPairs_iff pairOk_of_mem map_recs mem_es recs_map
    encoded_pairs_length colorOf)

/-- **Check of one record of a DOMINATING SET certificate.** A certificate for an instance
$(n, E, K)$ of DOMINATING SET gives each edge $(u, v)$ of $E$ a pair $(a, b)$ of natural numbers,
read as the colors of $u$ and of $v$; the record of the edge is $(u, v, a, b)$. For a natural number
$n$, the check of a record $(u, v, a, b)$ holds exactly when $u < n$, $v < n$, $u \ne v$, $b = v$
whenever $a = v$, and $a = u$ whenever $b = u$.

Source: derived here. -/
def single (n : ℕ) (r : Rec) : Bool :=
  decide (r.1 < n) && decide (r.2.1 < n) && r.1 != r.2.1 &&
    (if r.2.2.1 == r.2.1 then r.2.2.2 == r.2.1 else r.2.2.2 != r.1 || r.2.2.1 == r.1)

/-- **Link record of a DOMINATING SET certificate.** A certificate for an instance $(n, E, K)$ of
DOMINATING SET gives each edge $(u, v)$ of $E$ a pair $(a, b)$ of natural numbers, read as the
colors of $u$ and of $v$; the record of the edge is $(u, v, a, b)$. A record $(u, v, a, b)$ is a
link when $a = v$ or $b = u$, that is, when an endpoint has the other endpoint as color.

Source: derived here. -/
def link (r : Rec) : Bool := r.2.2.1 == r.2.1 || r.2.2.2 == r.1

/-- The linked endpoint of a record `(u, v, a, b)`: `u` when the color `a` of `u` is `v`, and `v`
otherwise. For a link record it is an endpoint whose color is the other endpoint. -/
private def linked (r : Rec) : ℕ := if r.2.2.1 = r.2.1 then r.1 else r.2.1

/-- **Certificate check for DOMINATING SET.** An instance of DOMINATING SET is a triple $(n, E, K)$
of a natural number $n$, a finite list $E = (e_1, \dots, e_m)$ of pairs of natural numbers, the
edges, and a natural number $K$, the bound. A certificate is a finite list $C = (c_1, \dots, c_k)$
of pairs of natural numbers. For $i \le \min(m, k)$, with $e_i = (u_i, v_i)$ and $c_i = (a_i, b_i)$,
the record of the $i$-th edge is $(u_i, v_i, a_i, b_i)$, and $a_i$ and $b_i$ are read as the colors
of $u_i$ and of $v_i$. The certificate passes the check for $(n, E, K)$ exactly when:

* $k = m$;
* every record $(u, v, a, b)$ has $u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and
  $a = u$ whenever $b = u$;
* any two records $(u, v, a, b)$ and $(u', v', a', b')$ at different positions have
  $(u, v) \ne (u', v')$ and $(u, v) \ne (v', u')$, and give equal endpoints equal colors: $a = a'$
  when $u = u'$, $a = b'$ when $u = v'$, $b = a'$ when $v = u'$, and $b = b'$ when $v = v'$;
* $n \le K + T$, where $T$ is the number of link records, the records $(u, v, a, b)$ with $a = v$
  or $b = u$.

Source: derived here. -/
def ok (n K : ℕ) (es cs : List (ℕ × ℕ)) : Bool :=
  es.length == cs.length && (recs es cs).all (single n) && allPairs (recs es cs) &&
    decide (n ≤ K + (recs es cs).countP link)

/-- **Certificate verifier for DOMINATING SET.** For bit strings $x$ and $w$, the verifier accepts
$(x, w)$ exactly when the canonical bitstring decoder reads from $x$ an instance $(n, E, K)$ of
DOMINATING SET, a triple of a natural number $n$, a finite list $E$ of pairs of natural numbers and
a natural number $K$, reads from $w$ a finite list $C$ of pairs of natural numbers, and $C$ passes
the certificate check for $(n, E, K)$. That check asks that $C$ give each edge $(u, v)$ of $E$, in
order, one pair $(a, b)$, read as the colors of $u$ and of $v$; that every edge have $u < n$,
$v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and $a = u$ whenever $b = u$; that no two edges
be equal or reversed, and that equal endpoints get equal colors; and that $n \le K + T$, where $T$
is the number of edges with $a = v$ or $b = u$.

Source: derived here. -/
def dsCheck (x w : List Bool) : Bool :=
  match bitDecode (α := DominatingSetInstance) x, bitDecode (α := List (ℕ × ℕ)) w with
  | some (n, es, K), some cs => ok n K es cs
  | _, _ => false

/-! ### Basic facts -/

theorem single_iff (n : ℕ) (r : Rec) : single n r = true ↔
    r.1 < n ∧ r.2.1 < n ∧ r.1 ≠ r.2.1 ∧ (r.2.2.1 = r.2.1 → r.2.2.2 = r.2.1) ∧
      (r.2.2.2 = r.1 → r.2.2.1 = r.1) := by
  by_cases h : r.2.2.1 = r.2.1
  · simp only [single, h, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, beq_iff_eq, true_implies]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      exact ⟨h₁, h₂, h₃, h₄, fun h₅ => absurd (h₄.symm.trans h₅) (Ne.symm h₃)⟩
    · rintro ⟨h₁, h₂, h₃, h₄, -⟩
      exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  · have h' : (r.2.2.1 == r.2.1) = false := by simpa using h
    simp only [single, h', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq, h, false_implies, true_and]
    tauto

/-- On records with distinct endpoints that pass `allPairs`, `colorOf` gives every endpoint the
color its record gives it. -/
private theorem colorOf_rec {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r : Rec} (hr : r ∈ rs) : colorOf rs r.1 = r.2.2.1 ∧ colorOf rs r.2.1 = r.2.2.2 := by
  have huv := hs r hr
  constructor
  · unfold colorOf
    cases hf : rs.find? (fun r' => r'.1 == r.1 || r'.2.1 == r.1) with
    | none =>
      have := List.find?_eq_none.1 hf r hr
      simp at this
    | some r' =>
      have hr' := List.mem_of_find?_eq_some hf
      have hq := List.find?_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hq
      by_cases he : r' = r
      · subst he
        simp
      · have hpo := (pairOk_iff r' r).1 (pairOk_of_mem hp hr' hr he)
        dsimp only
        split_ifs with h₁
        · exact hpo.2.2.1 h₁
        · exact hpo.2.2.2.2.1 (hq.resolve_left h₁)
  · unfold colorOf
    cases hf : rs.find? (fun r' => r'.1 == r.2.1 || r'.2.1 == r.2.1) with
    | none =>
      have := List.find?_eq_none.1 hf r hr
      simp at this
    | some r' =>
      have hr' := List.mem_of_find?_eq_some hf
      have hq := List.find?_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hq
      by_cases he : r' = r
      · subst he
        simp [huv]
      · have hpo := (pairOk_iff r' r).1 (pairOk_of_mem hp hr' hr he)
        dsimp only
        split_ifs with h₁
        · exact hpo.2.2.2.1 h₁
        · exact hpo.2.2.2.2.2 (hq.resolve_left h₁)

private theorem nodup_of_allPairs {rs : List Rec} (hp : allPairs rs = true) : rs.Nodup :=
  ((allPairs_iff rs).1 hp).imp fun {r s} h hrs => by
    subst hrs
    exact ((pairOk_iff r r).1 h).1 ⟨rfl, rfl⟩

/-- For a list of records with distinct endpoints that passes `allPairs`, the two endpoints of a
link record of the list are its linked endpoint and the color that `colorOf` gives that
endpoint. -/
private theorem link_ends {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r : Rec} (hr : r ∈ rs) (hl : link r = true) :
    (r.1 = linked r ∧ r.2.1 = colorOf rs (linked r)) ∨
      (r.2.1 = linked r ∧ r.1 = colorOf rs (linked r)) := by
  obtain ⟨c₁, c₂⟩ := colorOf_rec hs hp hr
  simp only [link, Bool.or_eq_true, beq_iff_eq] at hl
  unfold linked
  split_ifs with h
  · exact Or.inl ⟨rfl, by rw [c₁, h]⟩
  · exact Or.inr ⟨rfl, by rw [c₂, hl.resolve_left h]⟩

/-- In a list of records with distinct endpoints that passes `allPairs`, two link records with the
same linked endpoint are equal. -/
private theorem linked_inj {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r s : Rec} (hr : r ∈ rs) (hs' : s ∈ rs) (hlr : link r = true) (hls : link s = true)
    (he : linked r = linked s) : r = s := by
  by_contra hne
  have hpo := (pairOk_iff r s).1 (pairOk_of_mem hp hr hs' hne)
  rcases link_ends hs hp hr hlr with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
    rcases link_ends hs hp hs' hls with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> rw [he] at a₁ a₂
  · exact hpo.1 ⟨a₁.trans b₁.symm, a₂.trans b₂.symm⟩
  · exact hpo.2.1 ⟨a₁.trans b₁.symm, a₂.trans b₂.symm⟩
  · exact hpo.2.1 ⟨a₂.trans b₂.symm, a₁.trans b₁.symm⟩
  · exact hpo.1 ⟨a₂.trans b₂.symm, a₁.trans b₁.symm⟩

/-- In a list of records that all pass `single n` and that passes `allPairs`, the vertex that a
link record of the list names as the color of its linked endpoint has itself as color. -/
private theorem colorOf_partner {n : ℕ} {rs : List Rec} (hs : ∀ r ∈ rs, single n r = true)
    (hp : allPairs rs = true) {r : Rec} (hr : r ∈ rs) (hl : link r = true) :
    colorOf rs (colorOf rs (linked r)) = colorOf rs (linked r) := by
  have hs' : ∀ r ∈ rs, r.1 ≠ r.2.1 := fun r hr => ((single_iff n r).1 (hs r hr)).2.2.1
  obtain ⟨-, -, -, h₁, h₂⟩ := (single_iff n r).1 (hs r hr)
  obtain ⟨c₁, c₂⟩ := colorOf_rec hs' hp hr
  simp only [link, Bool.or_eq_true, beq_iff_eq] at hl
  unfold linked
  split_ifs with h
  · rw [c₁, h, c₂, h₁ h]
  · rw [c₂, hl.resolve_left h, c₁, h₂ (hl.resolve_left h)]

/-- For a finite set `F` of numbers below `n`, there are `n - |F|` vertices `v < n` outside `F`. -/
private theorem card_filter_not_mem {n : ℕ} {F : Finset ℕ} (hF : ∀ x ∈ F, x < n) :
    (Finset.univ.filter fun v : Fin n => v.val ∉ F).card = n - F.card := by
  have h₁ := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun v : Fin n => v.val ∈ F)
  have h₂ : (Finset.univ.filter fun v : Fin n => v.val ∈ F).card = F.card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv
      simpa using hv
    · intro a _ b _ h
      exact Fin.ext h
    · intro x hx
      exact ⟨⟨x, hF x hx⟩, by simpa using hx, rfl⟩
  simp only [Finset.card_univ, Fintype.card_fin] at h₁
  omega

/-! ### Soundness -/

/-- **Soundness of the DOMINATING SET certificate check.** Let $(n, E, K)$ be an instance of
DOMINATING SET, a triple of a natural number $n$, a finite list $E$ of pairs of natural numbers and
a natural number $K$, and let $C$ be a finite list of pairs of natural numbers that passes the
certificate check for $(n, E, K)$. Then $(n, E, K)$ is well formed and has a dominating set of at
most $K$ vertices.

Well formed means that $E$ has no repeated entries and every $(u, v) \in E$ has $u < n$, $v < n$,
$u \ne v$ and $(v, u) \notin E$. A dominating set is a set $S$ of vertices of the graph on
$\{0, \dots, n - 1\}$ in which distinct $i$ and $j$ are adjacent when $(i, j)$ or $(j, i)$ belongs
to $E$, such that every vertex is in $S$ or adjacent to a vertex of $S$.

The certificate check for $(n, E, K)$ asks of a finite list $C$ of pairs of natural numbers that $C$
give each edge $(u, v)$ of $E$, in order, one pair $(a, b)$, read as the colors of $u$ and of $v$;
that every edge have $u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and $a = u$
whenever $b = u$; that no two edges be equal or reversed, and that equal endpoints get equal colors;
and that $n \le K + T$, where $T$ is the number of edges with $a = v$ or $b = u$.

Source: derived here. -/
theorem sound {n K : ℕ} {es cs : List (ℕ × ℕ)} (h : ok n K es cs = true) :
    WellFormed (n, es, K) ∧ DominatingSetFeasible (n, es, K) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hs⟩, hp⟩, hc⟩ := h
  have hmap := map_recs es cs hlen
  have hs₁ : ∀ r ∈ recs es cs, r.1 ≠ r.2.1 := fun r hr => ((single_iff n r).1 (hs r hr)).2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hmap]
    exact ((allPairs_iff _).1 hp).map _ fun r s hrs hEq => by
      have := (pairOk_iff r s).1 hrs
      simp only [Prod.mk.injEq] at hEq
      exact this.1 hEq
  · intro e he
    obtain ⟨r, hr, h₁, h₂⟩ := mem_es hlen he
    obtain ⟨hu, hv, huv, -, -⟩ := (single_iff n r).1 (hs r hr)
    refine ⟨h₁ ▸ hu, h₂ ▸ hv, fun h' => huv (h₁.trans (h'.trans h₂.symm)), fun hrev => ?_⟩
    obtain ⟨s, hs', g₁, g₂⟩ := mem_es hlen hrev
    have hne : r ≠ s := by
      rintro rfl
      exact huv (h₁.trans g₂.symm)
    exact ((pairOk_iff r s).1 (pairOk_of_mem hp hr hs' hne)).2.1
      ⟨h₁.trans g₂.symm, h₂.trans g₁.symm⟩
  · set rs := recs es cs with hrs
    let L := rs.filter fun r => link r
    let F : Finset ℕ := (L.map linked).toFinset
    have hL : ∀ r ∈ L, r ∈ rs ∧ link r = true := fun r hr => by
      simpa [L] using hr
    have hnd : (L.map linked).Nodup := by
      refine List.Nodup.map_on (fun r hr s hs' he => ?_) ((nodup_of_allPairs hp).filter _)
      exact linked_inj hs₁ hp (hL r hr).1 (hL s hs').1 (hL r hr).2 (hL s hs').2 he
    have hFc : F.card = rs.countP link := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map, List.countP_eq_length_filter]
    have hmem : ∀ x, x ∈ F ↔ ∃ r ∈ rs, link r = true ∧ linked r = x := fun x => by
      simp only [F, L, List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨r, ⟨h₁, h₂⟩, h₃⟩
        exact ⟨r, h₁, h₂, h₃⟩
      · rintro ⟨r, h₁, h₂, h₃⟩
        exact ⟨r, ⟨h₁, h₂⟩, h₃⟩
    have hlt : ∀ r ∈ rs, linked r < n := fun r hr => by
      obtain ⟨hu, hv, -⟩ := (single_iff n r).1 (hs r hr)
      unfold linked
      split_ifs
      · exact hu
      · exact hv
    have hFn : ∀ x ∈ F, x < n := fun x hx => by
      obtain ⟨r, hr, -, rfl⟩ := (hmem x).1 hx
      exact hlt r hr
    refine ⟨Finset.univ.filter fun v : Fin n => v.val ∉ F, ?_, fun v => ?_⟩
    · change (Finset.univ.filter fun v : Fin n => v.val ∉ F).card ≤ K
      rw [card_filter_not_mem hFn, hFc]
      omega
    · by_cases hv : v.val ∈ F
      · obtain ⟨r, hr, hl, hrv⟩ := (hmem _).1 hv
        obtain ⟨y, hy⟩ : ∃ y, colorOf rs (linked r) = y := ⟨_, rfl⟩
        have hyy : colorOf rs y = y := by
          rw [← hy]
          exact colorOf_partner hs hp hr hl
        have hends := link_ends hs₁ hp hr hl
        rw [hy, hrv] at hends
        obtain ⟨hu, hv', -⟩ := (single_iff n r).1 (hs r hr)
        have hyn : y < n := by
          rcases hends with ⟨-, h₂⟩ | ⟨-, h₂⟩
          · rw [← h₂]
            exact hv'
          · rw [← h₂]
            exact hu
        have hyF : y ∉ F := by
          intro hyF
          obtain ⟨s, hs', hls, hsy⟩ := (hmem y).1 hyF
          have hne := hs₁ s hs'
          have hse := link_ends hs₁ hp hs' hls
          rw [hsy, hyy] at hse
          rcases hse with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
          · exact hne (g₁.trans g₂.symm)
          · exact hne (g₂.trans g₁.symm)
        refine Or.inr ⟨⟨y, hyn⟩, by simpa using hyF, ?_⟩
        have hre : (r.1, r.2.1) ∈ es := by
          rw [← hmap]
          exact List.mem_map.2 ⟨r, hr, rfl⟩
        change (⟨y, hyn⟩ : Fin n) ≠ v ∧ ((y, v.val) ∈ es ∨ (v.val, y) ∈ es)
        refine ⟨fun h => hyF (by rw [show y = v.val from congrArg Fin.val h]; exact hv), ?_⟩
        rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · right
          rw [← h₁, ← h₂]
          exact hre
        · left
          rw [← h₁, ← h₂]
          exact hre
      · exact Or.inl (by simpa using hv)

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification
/-!
## DOMINATING SET: completeness of the certificate and the NP characterization
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Rec recs pairOk allPairs pairOk_iff allPairs_iff recs_map encoded_pairs_length witnessBound
    eval_witnessBound)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check (enc_le_be)

/-- **Completeness of the DOMINATING SET certificate check.** Let $(n, E, K)$ be an instance of
DOMINATING SET, a triple of a natural number $n$, a finite list $E$ of pairs of natural numbers and
a natural number $K$, that is well formed and has a dominating set of at most $K$ vertices. Then
some finite list $C$ of pairs of natural numbers passes the certificate check for $(n, E, K)$, has
as many entries as $E$, and has both components of each of its pairs among the endpoints of the
edges of $E$.

Well formed means that $E$ has no repeated entries and every $(u, v) \in E$ has $u < n$, $v < n$,
$u \ne v$ and $(v, u) \notin E$. A dominating set is a set $S$ of vertices of the graph on
$\{0, \dots, n - 1\}$ in which distinct $i$ and $j$ are adjacent when $(i, j)$ or $(j, i)$ belongs
to $E$, such that every vertex is in $S$ or adjacent to a vertex of $S$.

The certificate check for $(n, E, K)$ asks of a finite list $C$ of pairs of natural numbers that $C$
give each edge $(u, v)$ of $E$, in order, one pair $(a, b)$, read as the colors of $u$ and of $v$;
that every edge have $u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and $a = u$
whenever $b = u$; that no two edges be equal or reversed, and that equal endpoints get equal colors;
and that $n \le K + T$, where $T$ is the number of edges with $a = v$ or $b = u$.

Source: derived here. -/
theorem complete {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K))
    (hf : DominatingSetFeasible (n, es, K)) :
    ∃ cs : List (ℕ × ℕ), ok n K es cs = true ∧ cs.length = es.length ∧
      ∀ c ∈ cs, c.1 ∈ es.map Prod.fst ++ es.map Prod.snd ∧
        c.2 ∈ es.map Prod.fst ++ es.map Prod.snd := by
  classical
  obtain ⟨S, hSK, hdom⟩ := hf
  obtain ⟨hnd, hwf⟩ := hw
  have hd : ∀ v : Fin n, v ∉ S → ∃ u ∈ S, (Graph (n, es, K)).Adj u v := fun v hv =>
    (hdom v).resolve_left hv
  let d : ∀ v : Fin n, v ∉ S → Fin n := fun v hv => Classical.choose (hd v hv)
  have hdS : ∀ v hv, d v hv ∈ S := fun v hv => (Classical.choose_spec (hd v hv)).1
  have hdA : ∀ v hv, d v hv ≠ v ∧ (((d v hv).val, v.val) ∈ es ∨ (v.val, (d v hv).val) ∈ es) :=
    fun v hv => (Classical.choose_spec (hd v hv)).2
  let col : ℕ → ℕ := fun x =>
    if h : x < n then (if hx : (⟨x, h⟩ : Fin n) ∈ S then x else (d ⟨x, h⟩ hx).val) else x
  have hcol_in : ∀ x (h : x < n), (⟨x, h⟩ : Fin n) ∈ S → col x = x := fun x h hx => by
    simp only [col, h, hx, ↓reduceDIte]
  have hcol_out : ∀ x (h : x < n) (hx : (⟨x, h⟩ : Fin n) ∉ S), col x = (d ⟨x, h⟩ hx).val :=
    fun x h hx => by simp only [col, h, hx, ↓reduceDIte]
  have hcol_link : ∀ x y, x < n → y < n → col x = y → x ≠ y → col y = y := by
    intro x y hx hy hxy hne
    by_cases hS : (⟨x, hx⟩ : Fin n) ∈ S
    · exact absurd ((hcol_in x hx hS).symm.trans hxy) hne
    · rw [hcol_out x hx hS] at hxy
      have : (⟨y, hy⟩ : Fin n) = d ⟨x, hx⟩ hS := Fin.ext hxy.symm
      exact hcol_in y hy (this ▸ hdS _ hS)
  have hends : ∀ x ∈ es.map Prod.fst ++ es.map Prod.snd,
      col x ∈ es.map Prod.fst ++ es.map Prod.snd := by
    intro x hx
    have hxn : x < n := by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact (hwf e he).1
      · exact (hwf e he).2.1
    by_cases hS : (⟨x, hxn⟩ : Fin n) ∈ S
    · rw [hcol_in x hxn hS]
      exact hx
    · rw [hcol_out x hxn hS]
      simp only [List.mem_append, List.mem_map]
      rcases (hdA _ hS).2 with h | h
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨_, h, rfl⟩
  let g : ℕ × ℕ → ℕ × ℕ := fun e => (col e.1, col e.2)
  refine ⟨es.map g, ?_, by simp, ?_⟩
  · simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, recs_map,
      List.length_map, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hu, hv, huv, -⟩ := hwf e he
      rw [single_iff]
      exact ⟨hu, hv, huv, fun h => hcol_link _ _ hu hv h huv,
        fun h => hcol_link _ _ hv hu h (Ne.symm huv)⟩
    · rw [allPairs_iff, List.pairwise_map]
      refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
      rw [pairOk_iff]
      dsimp only
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, fun h => by simp only [g, h],
        fun h => by simp only [g, h], fun h => by simp only [g, h], fun h => by simp only [g, h]⟩
      have := (hwf e' he').2.2.2
      apply this
      have : (e'.2, e'.1) = e := Prod.ext h.1.symm h.2.symm
      rw [this]
      exact he
    · let p : ℕ × ℕ → Bool := fun e => col e.1 == e.2 || col e.2 == e.1
      have hcount : (es.map fun e => (e.1, e.2, (g e).1, (g e).2)).countP link =
          es.countP p := by
        rw [List.countP_map]
        rfl
      rw [hcount]
      let φ : Fin n → ℕ × ℕ := fun v =>
        if hv : v ∈ S then (v.val, v.val) else
          if (v.val, (d v hv).val) ∈ es then (v.val, (d v hv).val) else ((d v hv).val, v.val)
      have hφ : ∀ v ∈ Sᶜ, φ v ∈ (es.filter p).toFinset := by
        intro v hv
        rw [Finset.mem_compl] at hv
        rw [List.mem_toFinset, List.mem_filter]
        have hcv : col v.val = (d v hv).val := hcol_out v.val v.isLt hv
        simp only [φ, hv, ↓reduceDIte]
        split_ifs with h
        · exact ⟨h, by simp [p, hcv]⟩
        · exact ⟨(hdA v hv).2.resolve_right h, by simp [p, hcv]⟩
      have hinj : Set.InjOn φ (Sᶜ : Finset (Fin n)) := by
        intro v hv v' hv' he
        simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe] at hv hv'
        simp only [φ, hv, hv', ↓reduceDIte] at he
        split_ifs at he with h₁ h₂ h₂
        · exact Fin.ext (Prod.ext_iff.1 he).1
        · exact absurd ((Fin.ext (Prod.ext_iff.1 he).1 : v = d v' hv') ▸ hdS v' hv') hv
        · exact absurd ((Fin.ext (Prod.ext_iff.1 he).1.symm : v' = d v hv) ▸ hdS v hv) hv'
        · exact Fin.ext (Prod.ext_iff.1 he).2
      have h₁ := Finset.card_le_card_of_injOn φ hφ hinj
      have h₂ := List.toFinset_card_le (es.filter p)
      have h₃ := Finset.card_compl S
      rw [List.countP_eq_length_filter]
      simp only [Fintype.card_fin] at h₃
      have h₄ := Finset.card_le_univ S
      simp only [Fintype.card_fin] at h₄
      have hSK' : S.card ≤ K := hSK
      change n ≤ K + _
      omega
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    exact ⟨hends _ (List.mem_append_left _ (List.mem_map_of_mem he)),
      hends _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩

-- GRAPH COLORING's `witness_length_le` bounds the colors themselves; here the colors are vertices,
-- whose values need not be polynomial in the input length, so the bound is on their bit sizes.
private theorem witness_length_le (cs : List (ℕ × ℕ)) (M : ℕ)
    (h : ∀ c ∈ cs, c.1.size ≤ M ∧ c.2.size ≤ M) :
    (bitEncode cs).length ≤ cs.length * (6 * M + 3) := by
  rw [encoded_pairs_length]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h₁ := (h c (by simp)).1
    have h₂ := (h c (by simp)).2
    have := ih fun d hd => h d (by simp [hd])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- The endpoints of the edges of the instance decoded from `x` have sizes at most `2 |x|`. -/
private theorem endpoint_size_le {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hd : bitDecode (α := DominatingSetInstance) x = some (n, es, K)) :
    ∀ y ∈ es.map Prod.fst ++ es.map Prod.snd, y.size ≤ 2 * x.length := by
  obtain ⟨p, r, hx, -, hr⟩ := decoded_pair_parts hd
  obtain ⟨p₂, r₂, hr', hp₂, -⟩ := decoded_pair_parts hr
  have hproj := ListNatPair.projection_length_le hp₂
  have hlx : x.length = 2 * p.length + 1 + (2 * p₂.length + 1 + r₂.length) := by
    rw [hx, hr', List.length_append, List.length_append, length_delimit, length_delimit]
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · have := MetaMathlibExt.BinaryNatEncoding.length_encodeNat y ▸ enc_le_be hy
    omega
  · have := MetaMathlibExt.BinaryNatEncoding.length_encodeNat y ▸ enc_le_be hy
    omega

/-- **Certificate characterization of DOMINATING SET.** For every bit string $x$, of length $|x|$,
the decision problem DOMINATING SET accepts $x$ exactly when some bit string $w$ of length at most
$15(|x| + 1)^2$ makes the certificate verifier accept $(x, w)$.

The decision problem accepts $x$ exactly when the canonical bitstring decoder reads from $x$ an
instance $(n, E, K)$, a triple of a natural number $n$, a finite list $E$ of pairs of natural
numbers and a natural number $K$, that is well formed and has a dominating set of at most $K$
vertices. Well formed means that $E$ has no repeated entries and every $(u, v) \in E$ has $u < n$,
$v < n$, $u \ne v$ and $(v, u) \notin E$. A dominating set is a set $S$ of vertices of the graph on
$\{0, \dots, n - 1\}$ in which distinct $i$ and $j$ are adjacent when $(i, j)$ or $(j, i)$ belongs
to $E$, such that every vertex is in $S$ or adjacent to a vertex of $S$.

The verifier accepts $(x, w)$ exactly when the decoder reads an instance $(n, E, K)$ from $x$ and a
finite list $C$ of pairs of natural numbers from $w$, and $C$ passes the certificate check for
$(n, E, K)$. The certificate check for $(n, E, K)$ asks of a finite list $C$ of pairs of natural
numbers that $C$ give each edge $(u, v)$ of $E$, in order, one pair $(a, b)$, read as the colors of
$u$ and of $v$; that every edge have $u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$
and $a = u$ whenever $b = u$; that no two edges be equal or reversed, and that equal endpoints get
equal colors; and that $n \le K + T$, where $T$ is the number of edges with $a = v$ or $b = u$.

Source: derived here. -/
theorem dominatingSetDec_iff (x : List Bool) : dominatingSetDec x = true ↔
    ∃ w : List Bool, w.length ≤ witnessBound.eval x.length ∧ dsCheck x w = true := by
  rw [eval_witnessBound]
  constructor
  · intro hx
    unfold dominatingSetDec at hx
    cases hd : bitDecode (α := DominatingSetInstance) x with
    | none => rw [hd] at hx; simp at hx
    | some i =>
      obtain ⟨n, es, K⟩ := i
      rw [hd] at hx
      simp only [decide_eq_true_eq] at hx
      obtain ⟨hw, hf⟩ := hx
      obtain ⟨cs, hok, hlen, hb⟩ := complete hw hf
      have hm : es.length ≤ x.length := decoded_middle_list_length_le hd
      have hs := endpoint_size_le hd
      refine ⟨bitEncode cs, ?_, ?_⟩
      · have := witness_length_le cs (2 * x.length) fun c hc =>
          ⟨hs _ (hb c hc).1, hs _ (hb c hc).2⟩
        rw [hlen] at this
        nlinarith
      · rw [dsCheck, hd, bitDecode_bitEncode]
        exact hok
  · rintro ⟨w, -, hc⟩
    unfold dsCheck at hc
    cases hd : bitDecode (α := DominatingSetInstance) x with
    | none => rw [hd] at hc; simp at hc
    | some i =>
      obtain ⟨n, es, K⟩ := i
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => rw [hd, hw] at hc; simp at hc
      | some cs =>
        rw [hd, hw] at hc
        unfold dominatingSetDec
        rw [hd]
        simp only [decide_eq_true_eq]
        exact sound hc

private theorem dominatingSetDec_mem_NP_of_isPolyTime
    (h : MetaMathlibExt.ComplexityTheory.IsPolyTime fun q : List Bool × List Bool =>
      dsCheck q.1 q.2) :
    dominatingSetDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  ⟨witnessBound, fun q => dsCheck q.1 q.2, h, fun x => dominatingSetDec_iff x⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

/-!
## DOMINATING SET is in NP

The check `ok` on decoded values is raw polynomial-time (`polyRaw_ok`). `PolyRaw.decodeElim` reads
the instance and the witness from bit strings, so the certificate verifier `dsCheck` is
polynomial-time (`isPolyTime_dsCheck`), and the certificate characterization gives
`dominatingSet_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Rec recs pairOk allPairs allPairs_iff)

attribute [local fun_prop] PolyRaw.le in
/-- The map sending an instance `(n, E, K)` and a certificate `C` to `ok n K E C` is raw
polynomial-time. -/
private theorem polyRaw_ok : PolyRaw fun z : DominatingSetInstance × List (ℕ × ℕ) =>
    ok z.1.1 z.1.2.2 z.1.2.1 z.2 := by
  have hr : PolyRaw fun z : DominatingSetInstance × List (ℕ × ℕ) => recs z.1.2.1 z.2 :=
    ((PolyRaw.comp (f := fun z : DominatingSetInstance × List (ℕ × ℕ) => (z.1.2.1, z.2))
      (by fun_prop) .zip).listMap (f := fun _ p => (p.1.1, p.1.2, p.2.1, p.2.2))
      (by fun_prop)).congr fun z => by simp only [recs, List.zip, List.map_zipWith]
  have hs : PolyRaw fun q : ℕ × Rec => single q.1 q.2 := by
    simp only [single, bne, beq_eq_decide, decide_eq_true_eq]
    fun_prop
  have hl : PolyRaw fun r : Rec => link r := by
    simp only [link, beq_eq_decide]
    fun_prop
  have hp : PolyRaw fun z : DominatingSetInstance × List (ℕ × ℕ) => allPairs (recs z.1.2.1 z.2) :=
    (hr.listPairwise (R := fun _ r s => pairOk r s) (by
      simp only [pairOk, bne, beq_eq_decide]
      fun_prop)).congr fun z => by rw [Bool.eq_iff_iff, decide_eq_true_eq, allPairs_iff]
  simp only [ok, List.countP_eq_length_filter, beq_eq_decide]
  fun_prop

/-- **The DOMINATING SET certificate verifier is polynomial-time.** The certificate verifier for
DOMINATING SET is the function that sends a pair $(x, w)$ of bit strings, an encoded instance and an
encoded certificate, to true or false. It accepts $(x, w)$ exactly when the canonical bitstring
decoder reads from $x$ an instance $(n, E, K)$, a triple of a natural number $n$, a finite list $E$
of pairs of natural numbers and a natural number $K$, reads from $w$ a finite list $C$ of pairs of
natural numbers, and $C$ passes the certificate check for $(n, E, K)$. The certificate check for
$(n, E, K)$ asks of a finite list $C$ of pairs of natural numbers that $C$ give each edge $(u, v)$
of $E$, in order, one pair $(a, b)$, read as the colors of $u$ and of $v$; that every edge have
$u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and $a = u$ whenever $b = u$; that no
two edges be equal or reversed, and that equal endpoints get equal colors; and that $n \le K + T$,
where $T$ is the number of edges with $a = v$ or $b = u$.

This function is polynomial-time computable with respect to the canonical bitstring encodings: there
are a multi-stack Turing machine with finitely many stacks, function labels and internal states and
a finite input stack alphabet, identifications of its input and output stack alphabets with the
booleans, and a polynomial $p$ with natural-number coefficients, such that for every pair $(x, w)$
the machine, started at its main function in its initial state with the encoding of $(x, w)$ on its
input stack and every other stack empty, halts within $p(N)$ steps, where $N$ is the length of that
encoding, with the encoding of the verifier's answer on its output stack, every other stack empty
and its internal state equal to its initial state.

Source: derived here. -/
theorem isPolyTime_dsCheck :
    MetaMathlibExt.ComplexityTheory.IsPolyTime fun q : List Bool × List Bool =>
      dsCheck q.1 q.2 := by
  have cl := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dl := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  -- Each decoded value is read as a list with one entry, empty when decoding fails.
  have hx := PolyRaw.of_bits <| PolyRaw.decodeElim (α := DominatingSetInstance)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cl polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dl polyDecodable_nat))
    (.singleton .id) []
  have hw := PolyRaw.of_bits <| PolyRaw.decodeElim cl dl (.singleton .id) []
  refine (((((PolyRaw.fst.comp hx).pair (PolyRaw.snd.comp hw)).comp .zip).any_comp
    (p := fun _ z => ok z.1.1 z.1.2.2 z.1.2.1 z.2) (PolyRaw.snd.comp polyRaw_ok)).congr
    fun q => ?_).isPolyTime
  rw [dsCheck]
  cases bitDecode (α := DominatingSetInstance) q.1 <;>
    cases bitDecode (α := List (ℕ × ℕ)) q.2 <;> simp

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- **DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem dominatingSet_mem_NP :
    dominatingSetDec ∈ Cslib.Complexity.NP :=
  Verification.dominatingSetDec_mem_NP_of_isPolyTime Verification.isPolyTime_dsCheck

end MetaMathlibExt.Complexity.NPComplete.DominatingSet
