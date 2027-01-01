# Size of a TEL◯-TBox

The *size* $|\mathcal T|$ of a [TEL◯-TBox](tel-next-tbox.md) $\mathcal T$ is the sum of the lengths of its concept inclusions, where

- $A \sqsubseteq \bigcirc^n B$ has length $|n| + 3$,
- $A \sqcap A' \sqsubseteq B$ has length $5$,
- $\exists r.A \sqsubseteq B$ and $A \sqsubseteq \exists r.B$ have length $6$.

That is, $|\mathcal T|$ is the number of symbols of the concept inclusions of $\mathcal T$ written one after another, where each concept name, each role name, $\sqsubseteq$, $\sqcap$, $\exists$ and the dot count as one symbol and $\bigcirc^n$ is written with $|n|$ symbols, as $n$ copies of $\bigcirc$ for $n \ge 0$ and $-n$ copies of $\bigcirc^-$ for $n < 0$.

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 2.1, paragraph "Syntax", p. 2. The authors' extended abstract, *Analysing temporal reasoning in description logics using formal grammars (IJCAI extended abstract)*, in *Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026)*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), defines TEL◯-TBoxes in Section 2, p. 8233.
