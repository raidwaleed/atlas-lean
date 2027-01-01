# NON-TAUTOLOGY OF 3DNF is NP-complete

The [NON-TAUTOLOGY OF 3DNF](non-tautology3-dnf-dec.md) decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a number $n$ and a Boolean expression $E$ in disjunctive normal form over $u_0, \dots, u_{n-1}$ with at least one disjunct, each disjunct a conjunction of exactly three literals (a literal may repeat, and complementary literals may occur together). Question: is there a truth assignment to $u_0, \dots, u_{n-1}$ that makes $E$ false, that is, under which every disjunct has a false literal?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [NON-TAUTOLOGY OF 3DNF belongs to NP](non-tautology3-dnf-mem-np.md), and [SAT reduces to NON-TAUTOLOGY OF 3DNF](sat-dec-poly-many-one-red-non-tautology3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO8] NON-TAUTOLOGY, comment: remains NP-complete for E in disjunctive normal form with three literals per disjunct.
- S. A. Cook, "The complexity of theorem-proving procedures", Proceedings of the 3rd Annual ACM Symposium on Theory of Computing (1971), 151-158, doi:10.1145/800157.805047.
