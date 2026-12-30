/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.FamilyFreeDCJ
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# FAMILY-FREE DCJ SIMILARITY: definitions

The decision problem of the family-free DCJ similarity, for the definitions of
`CSLibExt.Bioinformatics.Rearrangement.FamilyFreeDCJ`, on instances in which every gene of the
first genome has degree at most one and every gene of the second genome degree at most two in the
gene similarity graph.

INSTANCE: genomes $A$ and $B$ over the genes $\mathcal A = \{0, \ldots, n_A - 1\}$ and
$\mathcal B = \{0, \ldots, n_B - 1\}$, a normalized similarity
$\sigma : \mathcal A \times \mathcal B \to [0, 1]$ with rational values such that every gene of
$A$ has degree at most one and every gene of $B$ degree at most two in $GS_\sigma(A, B)$, and a
rational number $k \ge 0$.
QUESTION: is $s_{\mathrm{FFDCJ}}(A, B) \ge k$?

Representation: the genes of $A$ and of $B$ are given in unary, as lists of `true`s; the genomes
are adjacency lists over the extremities $0, \ldots, 2n - 1$ (gene $g$ has tail $2g$ and head
$2g + 1$), as in `MetaMathlibExt.Complexity.NPComplete.DCJMedian`; the similarity is a list of
entries $((a, b), (p, q))$ giving $\sigma(a, b) = p / q$, with $\sigma(a, b) = 0$ for the pairs
that no entry gives; and $k = p / q$ is a pair $(p, q)$.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances or to instances outside the degree restriction, are no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FamilyFreeDCJSimilarity

open Cslib.Bioinformatics.Rearrangement.FamilyFreeDCJ
open Cslib.Bioinformatics.Rearrangement.SingleCut (Genome)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian

/-- **Instance of FAMILY-FREE DCJ SIMILARITY.** The genes of the first genome $A$ and of the
second genome $B$ in unary (`n_A` and `n_B` entries `true`), the adjacency lists of $A$ and $B$
over their extremities, the similarity entries $((a, b), (p, q))$, each giving
$\sigma(a, b) = p / q$, and the threshold $(p, q)$, giving $k = p / q$.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
abbrev FFDCJSimilarityInstance :=
  List Bool × List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ

/-- **Genome list.** An adjacency list describes a genome on the genes $0, \ldots, n - 1$: no
adjacency is listed twice in either orientation, both extremities of each are below $2n$ and
distinct, and each extremity lies in at most one adjacency of the graph that the list gives
(`Cslib.Complexity.Karp.edgeGraph`). It is main's
`MetaMathlibExt.Complexity.NPComplete.DCJMedian.GenomeList` with the number of genes as a
parameter: that predicate reads the number of genes from a DCJ MEDIAN instance.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def IsGenomeList (n : ℕ) (adj : List (ℕ × ℕ)) : Prop :=
  adj.Nodup ∧ (∀ e ∈ adj, e.1 < 2 * n ∧ e.2 < 2 * n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ adj) ∧
    IsGenome (Cslib.Complexity.Karp.edgeGraph (2 * n) adj)

/-- **Genome of a genome list.** The genome on the genes $0, \ldots, n - 1$ (main's
`Cslib.Bioinformatics.Rearrangement.SingleCut.Genome`) whose adjacencies are those of a genome
list.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def genomeOfList (n : ℕ) (adj : List (ℕ × ℕ)) (h : IsGenomeList n adj) : Genome n :=
  ⟨Cslib.Complexity.Karp.edgeGraph (2 * n) adj, h.2.2⟩

/-- **Similarity list.** A list of similarity entries $((a, b), (p, q))$ for the genes
$a < n_A$ and $b < n_B$ is well formed when no pair $(a, b)$ has two entries and every entry has
$0 < q$ and $p \le q$, so that it gives a value $p / q$ in $[0, 1]$.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def IsSimilarityList (nA nB : ℕ) (l : List ((ℕ × ℕ) × ℕ × ℕ)) : Prop :=
  (l.map Prod.fst).Nodup ∧ ∀ e ∈ l, e.1.1 < nA ∧ e.1.2 < nB ∧ 0 < e.2.2 ∧ e.2.1 ≤ e.2.2

/-- **Similarity of a similarity list.** The normalized similarity that a list of entries
$((a, b), (p, q))$ gives: $\sigma(a, b) = p / q$ for the first entry of the pair $(a, b)$, and
$\sigma(a, b) = 0$ for a pair without an entry. The value is capped at $1$ so that it is a
normalized similarity for every list; for a well-formed similarity list (`IsSimilarityList`)
$p \le q$ and the cap changes nothing. The quotient $p / q$ is read with $x / 0 = 0$; entries of
well-formed similarity lists have $q > 0$.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def similarityOfList (nA nB : ℕ) (l : List ((ℕ × ℕ) × ℕ × ℕ)) :
    NormalizedSimilarity nA nB where
  sim a b := min 1 (((l.lookup ((a : ℕ), (b : ℕ))).map fun q => (q.1 : ℝ) / q.2).getD 0)
  nonneg a b := by
    refine le_min zero_le_one ?_
    cases l.lookup ((a : ℕ), (b : ℕ)) with
    | none => simp
    | some q => exact div_nonneg (Nat.cast_nonneg q.1) (Nat.cast_nonneg q.2)
  le_one _ _ := min_le_left _ _

/-- **Genes of the first genome.** The number $n_A$ of genes of the first genome of an instance,
the length of its unary gene list.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def genesA (i : FFDCJSimilarityInstance) : ℕ := i.1.length

/-- **Genes of the second genome.** The number $n_B$ of genes of the second genome of an instance,
the length of its unary gene list.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def genesB (i : FFDCJSimilarityInstance) : ℕ := i.2.1.length

/-- **Similarity of an instance.** The normalized similarity that the similarity entries of an
instance give (`similarityOfList`).

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def similarity (i : FFDCJSimilarityInstance) :
    NormalizedSimilarity (genesA i) (genesB i) :=
  similarityOfList (genesA i) (genesB i) i.2.2.2.2.1

/-- **Threshold of an instance.** The threshold $k = p / q$ that the pair $(p, q)$ of an instance
gives, with $x / 0 = 0$; well-formed instances have $q > 0$.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def threshold (i : FFDCJSimilarityInstance) : ℝ :=
  (i.2.2.2.2.2.1 : ℝ) / i.2.2.2.2.2.2

/-- **Well-formed instance.** The gene lists are unary numbers (all entries `true`), the two
adjacency lists are genome lists, the similarity list is well formed, and the threshold has a
positive denominator.

Source: introduced here, for problem FFDCJ-SIMILARITY of [F. V. Martinez, P. Feijão,
M. D. V. Braga and J. Stoye, *On the family-free DCJ distance and similarity* (the section "The
family-free DCJ similarity" (definition of $s_\sigma$ and problem FFDCJ-SIMILARITY) and
Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def WellFormed (i : FFDCJSimilarityInstance) : Prop :=
  (∀ b ∈ i.1, b = true) ∧ (∀ b ∈ i.2.1, b = true) ∧ IsGenomeList (genesA i) i.2.2.1 ∧
    IsGenomeList (genesB i) i.2.2.2.1 ∧ IsSimilarityList (genesA i) (genesB i) i.2.2.2.2.1 ∧
    0 < i.2.2.2.2.2.2

open Classical in
/-- **Degree restriction.** Every gene of the first genome has degree at most one and every gene
of the second genome degree at most two in the gene similarity graph $GS_\sigma(A, B)$ of the
instance.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def DegreeRestricted (i : FFDCJSimilarityInstance) : Prop :=
  (∀ a, (geneSimilarityGraph (similarity i)).degree (.inl a) ≤ 1) ∧
    ∀ b, (geneSimilarityGraph (similarity i)).degree (.inr b) ≤ 2

/-- **Yes-instance.** The two adjacency lists are genome lists, and the family-free DCJ
similarity of the two genomes is at least the threshold, $s_{\mathrm{FFDCJ}}(A, B) \ge k$.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def Feasible (i : FFDCJSimilarityInstance) : Prop :=
  ∃ (hA : IsGenomeList (genesA i) i.2.2.1) (hB : IsGenomeList (genesB i) i.2.2.2.1),
    threshold i ≤ ffdcjSimilarity (genomeOfList _ _ hA) (genomeOfList _ _ hB) (similarity i)

open Classical in
/-- **FAMILY-FREE DCJ SIMILARITY** as a decision problem over bitstrings, restricted to the
instances in which every gene of the first genome has degree at most one and every gene of the
second genome degree at most two in the gene similarity graph: a bitstring is accepted when it
decodes to a well-formed instance within the degree restriction whose family-free DCJ similarity
is at least the threshold.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def ffdcjSimilarityDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FFDCJSimilarityInstance) x with
  | some i => decide (WellFormed i ∧ DegreeRestricted i ∧ Feasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.FamilyFreeDCJSimilarity
