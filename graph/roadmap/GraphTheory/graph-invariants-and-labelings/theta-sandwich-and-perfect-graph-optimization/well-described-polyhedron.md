# Well-described polyhedron

A **well-described polyhedron** $(P;n,\varphi)$ consists of a set $P\subseteq\mathbb R^n$, a positive integer $n$ and an integer $\varphi\ge n+1$. There must be a finite list of inequalities $a^\top x\le\beta$ with $a\in\mathbb Q^n$ and $\beta\in\mathbb Q$ whose common solution set is $P$. Each entire row $(a,\beta)$, not just each coefficient, has binary length at most $\varphi$.

For a reduced fraction $p/q$ with $q>0$, count one sign bit and the binary lengths of $|p|$ and $q$, counting zero with zero magnitude bits. Add these lengths across a row. The lower bound $\varphi\ge n+1$ is automatic for a nonempty list of rows and is required even for the empty list, which describes $\mathbb R^n$.

## Sources

- N. Karalias, A. Rafiey, H. Xu, et al., "Geometric Algorithms for Neural Combinatorial Optimization with Constraints", arXiv:2510.24039v3, Appendix B, Definition B.1 (facet complexity and well-described polyhedron $(P; n, \varphi)$).
- O. Fercoq, "PageRank optimization applied to spam detection", arXiv:1203.1457v1, Section 3, Definitions 1-2 (citing GLS Definition 6.2.2 and Problem 2.1.4).
