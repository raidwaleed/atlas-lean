# Visible facts and common materializations for enriched ALCF abstractions

Let $\mathcal T$ be an [$\mathcal{ALCF}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) that [admits trivial models](tboxes-admitting-trivial-models.md). Let $\Sigma \subseteq \mathsf{sig}(\mathcal T)$ contain every role name of $\mathcal T$. Write $\mathcal T'$ for the $\Sigma$-abstraction of $\mathcal T$, $\mathcal U = \mathcal T^{\exists}$ for its auxiliary TBox and $\mathcal E = \mathcal T' \cup \mathcal U$ for its [enriched $\Sigma$-abstraction](enriched-abstractions.md).

Let $\mathcal D$ be a nonempty set of ABox assertions under the standard name assumption, allowing infinite sets as well as finite ABoxes. Its assertions may use any concept or role names, including the auxiliary names. Put $X = \mathsf{Ind}(\mathcal D)$, the set of individual names occurring in $\mathcal D$, and let $\mathcal D|_\Sigma$ consist of its assertions over $\Sigma$, possibly none. For an interpretation $\mathcal I$ whose domain contains $X$, let $F_\Sigma(\mathcal I)$ be the set of all assertions $A(a)$ and $r(a,b)$ true in $\mathcal I$ with concept name $A$ or role name $r$ in $\Sigma$ and individuals $a,b$ in $X$.

1. The sets $F_\Sigma(\mathcal I)$ realized by models $\mathcal I$ of $\mathcal E$ and $\mathcal D$ are exactly those realized by models of $\mathcal T$ whose domains contain $X$ and which satisfy every assertion of $\mathcal D|_\Sigma$.
2. Suppose in addition that $\mathcal T$ is $\Sigma$-extensional and $\mathcal D$ is consistent with $\mathcal E$. Some model $\mathcal M$ of $\mathcal E$ and $\mathcal D$ is a [materialization](materializable-tboxes.md) for both $\mathcal E$ and $\mathcal U$ on $\mathcal D$. That is, for every positive existential query $q(\vec x)$ and every tuple $\vec a$ from $X$ of the same length as $\vec x$, including the empty tuple for a Boolean query,

    $$
    \mathcal M \models q(\vec a) \quad\Longleftrightarrow\quad
    \mathcal E, \mathcal D \models q(\vec a) \quad\Longleftrightarrow\quad
    \mathcal U, \mathcal D \models q(\vec a).
    $$

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [TBoxes that admit trivial models](tboxes-admitting-trivial-models.md)
- [Σ-extensional TBoxes](sigma-extensional-tboxes.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)

## Proof depends on

- [A hom-initial model for the auxiliary TBox of an enriched abstraction](hom-initial-model-for-the-auxiliary-tbox.md): the word model $\mathcal I^\exists_{\mathcal D}$, a model of $\mathcal U$ and $\mathcal D$, with a homomorphism fixing $X$ into every model of $\mathcal U$ and $\mathcal D$. The linked lemma takes a finite ABox, and $\mathcal D$ may be infinite even when $\mathcal D|_\Sigma$ is finite; the same construction works: given a model $\mathcal M$, send each name $a$ to itself and, recursively on the length of words, send $wr_B$ to an $r_B$-successor and $ws_B$ to an $s_B$-successor in $Z_B$ of the image of $w$, which exist as $\mathcal M$ satisfies the auxiliary inclusions $\top\sqsubseteq\exists r_B.\top$ and $\top\sqsubseteq\exists s_B.Z_B$; the facts of $\mathcal D$ hold in $\mathcal M$, so all facts are preserved (plain text for the extension).
- [Positive existential queries are preserved under homomorphisms of interpretations](positive-existential-queries-are-preserved-under-homomorphisms.md): for the homomorphisms into and out of $\mathcal I^\exists_{\mathcal D}$.
- [Decoding concepts from a Σ-abstraction](decoding-concepts-from-a-sigma-abstraction.md): with $B^{\mathcal J}=H_B^{\mathcal I}$ for $B\notin\Sigma$ and all else unchanged, $C^{\mathcal J}=(C')^{\mathcal I}$ for every concept $C$ of $\mathcal T$. The linked lemma assumes a model of the enriched abstraction, but its induction never uses it, so it is used here for arbitrary interpretations: for a concept name $A\in\Sigma$ both sides are $A^{\mathcal I}$; for $B\notin\Sigma$ both are $H_B^{\mathcal I}$; the Boolean cases follow from the induction hypothesis; and for $\exists r.C$ and $\forall r.C$ the role $r$ lies in $\Sigma$, so $r^{\mathcal J}=r^{\mathcal I}$, and $(\exists r.C)'=\exists r.C'$, $(\forall r.C)'=\forall r.C'$ (plain text for this reading).
- In the construction from $\mathcal T$ to $\mathcal E$, the only $r_B$-successors of a point $d$ are its word child $dr_B$ and the names $e$ with $r_B(d,e)\in\mathcal D$; a fresh $s_B$-child is attached to an element $e$ only when $e$ is an $r_B$-successor of some point of $B^{\mathcal J}$. The word child $dr_B$ has $d$ as its only $r_B$-predecessor, so for $d\notin B^{\mathcal J}$ it is never patched and keeps only the $s_B$-child $dr_Bs_B\in Z_B$, which makes $H_B$ false at $d$ (plain text).
- [Σ-extensional TBoxes](sigma-extensional-tboxes.md) and [TBoxes that admit trivial models](tboxes-admitting-trivial-models.md): a model of $\mathcal T$ with domain $\mathsf{Ind}(\mathcal D|_\Sigma)$ and exactly the $\Sigma$-facts of $\mathcal D|_\Sigma$ when $\mathcal D|_\Sigma$ is finite and nonempty, and one-element models with all names empty.
- Models of an $\mathcal{ALCF}$-TBox are closed under disjoint unions: by induction a concept has the same extension at an element of a component as in that component, and functionality is checked inside components (plain text).
- Every model of $\mathcal E$ is a model of $\mathcal U\subseteq\mathcal E$, so certain answers over $\mathcal U$ are certain answers over $\mathcal E$ (plain text).

## Expansion

- Point 2 when $\mathcal D|_\Sigma$ is infinite: Σ-extensionality is defined for finite ABoxes, and the proof here needs a model of $\mathcal T$ with domain exactly $\mathsf{Ind}(\mathcal D|_\Sigma)$ and exactly its $\Sigma$-facts.

## Sources

The result is derived here. For definitions and conventions only, the linked pages credit [C. Lutz and F. Wolter, *The data complexity of description logic ontologies*, Logical Methods in Computer Science 13(4), Paper 7, 2017 (Section 2, pp. 5–7; Section 3, pp. 10–11 and 15; Section 6, pp. 31 and 33) (not read; unverified)][lutzwolter2017dlcomplexity].

[lutzwolter2017dlcomplexity]: https://arxiv.org/abs/1611.02453v3
