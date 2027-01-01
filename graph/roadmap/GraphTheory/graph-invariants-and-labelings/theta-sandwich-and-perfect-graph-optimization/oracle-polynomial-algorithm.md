# Oracle-polynomial algorithms for geometric queries

Fix the problem to be solved and the problem supplied by an oracle. Both must be strong problems on a well-described polyhedron or weak problems on a centered convex body. The algorithm receives the size data of the set and a rational query for the first problem. It has access to the set through the oracle for the second problem. The oracle receives rational query data and returns a correct reply, with rational entries for any vector.

Let $b$ be a polynomial bounding the bit length of each oracle reply in the length of the question. In this geometric model we count the size data of the set in each question, in addition to the rational data sent to the oracle. This is our convention for applying the general bound of Grötschel, Lovász and Schrijver.

An oracle Turing machine is **oracle-polynomial** if for every such bound $b$ there is a polynomial $p$ such that, in every dimension and on every input, the machine halts after at most $p(L)$ elementary bit steps and oracle calls in total, for every choice of correct replies obeying $b$. Each call counts once; processing the reply costs bit steps. The bound $p$ may depend on $b$ but not on the instance or the replies.

Here $L$ is the length of the original input, not of the dialogue with the oracle. It is $n+\varphi$ for the polyhedron or $n+\langle R\rangle+\langle r\rangle+\langle a_0\rangle$ for the body, plus the binary length of the query vector and any tolerance. The time bound alone does not assert correctness of the algorithm's output.

By contrast, a uniform bound on the step and call counters for a fixed class of allowed oracle behaviors requires one polynomial in $L$ for that entire class. The counter bound itself imposes no restriction on reply lengths. The definition above first fixes $b$ and does not require a single $p$ to work for all $b$.

## Depends on

- [Well-described polyhedron](well-described-polyhedron.md): the parameters for strong problems.
- [Centered convex body with rational ball data](centered-convex-body.md): the parameters for weak problems.
- [Encoding length of a geometric oracle query](geometric-query-length.md): size of the initial input and of each oracle query.
- [Correct replies to geometric oracle queries](correct-geometric-oracle-replies.md): allowed replies for each problem.

## Proof depends on

None.

## Sources

- M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, Springer (1988), §1.2, General Assumption (1.2.1) and the running time definition, pp. 26–27 (reply lengths and oracle-polynomial time).
- M. Grotschel, L. Lovasz, A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", Combinatorica 1 (1981).
