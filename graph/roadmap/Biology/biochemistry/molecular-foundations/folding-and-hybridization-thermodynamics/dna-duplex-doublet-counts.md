# Nearest-neighbor doublet counts in a DNA duplex

Let $x=x_1\cdots x_n$ be the top strand of a linear, fully paired Watson–Crick DNA duplex, with $n\ge 2$. Read the top strand from $5'$ to $3'$ and the bottom strand from $3'$ to $5'$. Write $\bar a$ for the complement of a base $a$ ($A\leftrightarrow T$, $C\leftrightarrow G$). The doublet $ab/\bar a\bar b$ has top word $ab$; reading the other strand from $5'$ to $3'$ gives the same doublet with top word $\bar b\bar a$.

Use the following representatives, in order, for the ten doublet classes:

$$
\begin{aligned}
&AA/TT,\quad AT/TA,\quad TA/AT,\quad CA/GT,\quad GT/CA,\\
&CT/GA,\quad GA/CT,\quad CG/GC,\quad GC/CG,\quad GG/CC.
\end{aligned}
$$

Let $u_i$ be the top word of representative $i$ and let $\mathrm{RC}$ denote reverse complementation. The **doublet-count map** assigns to $x\in\{A,C,G,T\}^n$ the vector $(n_1(x),\ldots,n_{10}(x))\in\mathbb N^{10}$ with

$$
n_i(x)=\#\{j\in\{1,\ldots,n-1\}:x_jx_{j+1}\in\{u_i,\mathrm{RC}(u_i)\}\}.
$$

Each starting position counts once, even when $u_i=\mathrm{RC}(u_i)$.

## Depends on

- [Watson–Crick complementation](../../../bioinformatics/sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/dna-complement.md)
- [Reverse complement of a word](../../../bioinformatics/sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/rc-2.md)

## Proof depends on

None.

## Sources

- D. Tulpan, M. Andronescu and S. Leger, “Free energy estimation of short DNA duplex hybridizations”, *BMC Bioinformatics* 11 (2010), 105, <https://doi.org/10.1186/1471-2105-11-105> (PMC2837027.1, CC BY 2.0), Methods, “The TNN-Triplets-PM Model”, opening paragraph (strand orientations and the ten doublets up to rotation); “Model training and testing”, opening paragraph, and Table 5, steps 1–4 (two-base windows and the row of doublet counts).
