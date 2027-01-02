# Frameshift-aware score of a coding sequence alignment

**Setting.** Let $\Sigma$ be an alphabet and let $(A', B')$ be an [alignment](../alignment.md) over $\Sigma$: two rows of equal length, in which each column holds a letter or a gap in each row. Let $A$ and $B$ be the words of the letters of $A'$ and of $B'$, read in order. The *codons* of a word $X$ are its factors $X_{3i-2}X_{3i-1}X_{3i}$ with $3i \le |X|$. Each codon is identified by the column of its last letter. A codon of a row is *grouped* if its three letters are in three consecutive columns. In the intended case $\Sigma = \{A, C, G, T\}$, the words $A$ and $B$ are coding DNA sequences, and no column holds two gaps.

**Classes.** For $(X, Y) = (A, B)$ and for $(X, Y) = (B, A)$ each codon of $X$ is in one of four classes:

- **IM** (in-frame matching): it is grouped and faces a codon of $Y$ in the same three columns;
- **FSext** (frameshift extension): it is grouped and faces three letters of $Y$ that are not a codon of $Y$;
- **InDel**: it is grouped and faces three gaps;
- **FSinit** (frameshift initiation): all other codons of $X$.

The sets of the columns of these codons are $\mathrm{IM}_{X\to Y}$, $\mathrm{FSext}_{X\to Y}$, $\mathrm{InDel}_{X\to Y}$ and $\mathrm{FSinit}_{X\to Y}$. The set $\mathrm{MFS}_{X\to Y}$ consists of the columns that hold a letter of an FSinit codon of $X$ in the one row and a letter of $Y$ in the other.

**Score.** Let $K$ be a division ring, for example $\mathbb{R}$. Let $s_{aa}$ be a score on pairs of amino acids and $s_{an}$ a score on pairs of letters, with values in $K$, and let $\texttt{gap}, \texttt{fs\_open}, \texttt{fs\_extend} \in K$. A map translates each triple of letters into an amino acid, and $s_{aa}$ of two triples is the score of their amino acids. The score of $(A',B')$ is

$$
\begin{aligned}
\mathrm{score}(A',B')=&\sum_{k\in\mathrm{IM}_{A\to B}}s_{aa}\big(A'[k-2..k],B'[k-2..k]\big)\\
&+\sum_{X\to Y}\Big[\sum_{k\in\mathrm{FSext}_{X\to Y}}\Big(\tfrac12 s_{aa}\big(X'[k-2..k],Y'[k-2..k]\big)+\texttt{fs\_extend}\Big)+|\mathrm{InDel}_{X\to Y}|\,\texttt{gap}\\
&\qquad+\Big(\tfrac{|X|}{3}-|\mathrm{IM}_{X\to Y}|-|\mathrm{FSext}_{X\to Y}|-|\mathrm{InDel}_{X\to Y}|\Big)\texttt{fs\_open}+\sum_{k\in\mathrm{MFS}_{X\to Y}}\tfrac12 s_{an}\big(X'[k],Y'[k]\big)\Big],
\end{aligned}
$$

where the outer sum runs over the two directions $A\to B$ and $B\to A$, and $X'[k-2..k]$ stands for the three letters of the row $X'$ in the columns $k-2$, $k-1$, $k$. The divisions are those of $K$, with $x/0 = 0$: if $2 = 0$ in $K$ the halves are $0$, and if $3 = 0$ the quotient $|X|/3$ is $0$.

## Remarks

The source's claims beyond the statement above. A *coding DNA sequence* (CDS) is a word over $\Sigma_N = \{A, C, G, T\}$ whose length is a multiple of $3$. The source scores [valid alignments](../is-alignment.md) of two CDS, which have no column of two gaps, and an alignment of two CDS $A$ and $B$ always means such a valid alignment. It works with symmetric scores $s_{aa}$ and $s_{an}$ and negative costs $\texttt{gap}$, $\texttt{fs\_open}$ and $\texttt{fs\_extend}$. For two CDS the three letters that an FSext codon faces overlap two codons of the other CDS. Synonymous codons have the same amino acid, so they score as identical.

The sets $\mathrm{IM}_{A\to B}$ and $\mathrm{IM}_{B\to A}$ are equal. For a CDS $X$ and real scores the coefficient of $\texttt{fs\_open}$ is the number of FSinit codons of $X$, because $X$ has $|X|/3$ codons.

## Context

Classical frameshift-aware aligners penalize only the opening of a frameshift, so a long stretch translated in a shifted frame has the same frameshift penalty as a short one. For valid alignments of two CDS, real scores and negative costs, this score charges every codon translated in a shifted frame (an FSext codon) a fixed extension cost while still scoring its amino-acid similarity at half weight per direction, and charges each FSinit codon an opening cost, so the alignment can distinguish a genuine short frameshift from a spurious long one. In-frame matches are counted once (both directions coincide), while frameshifted material is scored from each sequence's own reading frame, hence the factors $\tfrac12$.

## Sources

- S. Jammali, E. Kuitche, A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, "Aligning coding sequences with frameshift extension penalties", Algorithms for Molecular Biology 12 (2017), article 10, sections "Preliminaries: Score of CDS alignment" and "Method": Definitions 1–4, Lemmas 1–2 and Theorem 1, <https://doi.org/10.1186/s13015-017-0101-4>; preprint arXiv:1610.08809, <https://doi.org/10.48550/arXiv.1610.08809>.
