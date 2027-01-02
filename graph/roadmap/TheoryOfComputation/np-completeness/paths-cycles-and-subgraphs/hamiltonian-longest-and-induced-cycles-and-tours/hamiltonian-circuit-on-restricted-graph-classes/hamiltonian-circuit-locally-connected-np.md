# HAMILTONIAN CIRCUIT ON LOCALLY CONNECTED GRAPHS is NP-complete

The decision problem HAMILTONIAN CIRCUIT ON LOCALLY CONNECTED GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT on locally connected graphs belongs to NP](hamiltonian-circuit-locally-connected-me.md), and [SAT reduces to HAMILTONIAN CIRCUIT on locally connected graphs](sat-dec-poly-many-one-red-hamiltonian-ci-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
- V. S. Gordon, Y. L. Orlovich, C. N. Potts and V. A. Strusevich, "Hamiltonian properties of locally connected graphs with bounded vertex degree", Discrete Applied Mathematics 159 (2011), 1759-1774, doi:10.1016/j.dam.2010.10.005 (NP-complete already for maximum degree 7).
