# Encoding length of a geometric oracle query

Write $\langle u\rangle$ for the sum of the binary lengths of the rational entries of $u$. For a reduced fraction $p/q$ with $q>0$, count one sign bit plus the binary lengths of $|p|$ and $q$, with zero magnitude taking zero bits.

The length $L$ of a [geometric oracle query](geometric-oracle-query.md) adds the length of its point or cost vector $v$ and any tolerance to the size of the set data:

- For strong separation or optimization over a [well-described polyhedron](well-described-polyhedron.md) $(P;n,\varphi)$, the set has length $n+\varphi$, so $L=n+\varphi+\langle v\rangle$. Both integers count in unary; the list of inequalities is not part of the input.
- For weak membership or optimization over a [centered convex body](centered-convex-body.md) $(K;n,R,r,a_0)$, the set has length $n+\langle R\rangle+\langle r\rangle+\langle a_0\rangle$. Add $\langle v\rangle+\langle\delta\rangle$ for the vector and the positive rational tolerance $\delta$.

## Sources

- O. Fercoq, "PageRank optimization applied to spam detection", arXiv:1203.1457v1, Section 3, Definition 1 (polyhedral input length).
- D. Dadush, C. Peikert, S. Vempala, "Enumerative Lattice Algorithms in Any Norm via M-Ellipsoid Coverings", arXiv:1011.5666v4, Appendix B.2 (rational ball data).
