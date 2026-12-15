# Reconstructing surfaces with sharp edges and corners from samples

**Question as posed (TOPP 26).** Given a sufficiently dense sample of points on a surface in $\mathbb{R}^3$ (an $\varepsilon$-sample, in the sense of [local feature size and ε-samples](local-feature-size-and-epsilon-samples.md)), reconstruct a surface [homeomorphic](../../../../Topology/topological-spaces/homeomorphism.md) to the original.

For smooth closed surfaces, see [the Cocone algorithm reconstructs smooth closed surfaces up to homeomorphism](the-cocone-algorithm-reconstructs-smooth-closed-surfaces.md).

## Remarks

At revision e82a6ed, The Open Problems Project lists problem 26 as open for sharp edges and corners and records the smooth case as solved (Status/Conjectures; Partial and Related Results). Amenta and Bern ask whether the crust method can be extended to inputs that have creases and corners, and give machine parts as an example (Section 7, p. 503). Amenta, Choi, Dey and Leekha also identify these features as a remaining challenge (Section 7, p. 221). Dey asks for both a suitable sampling model and a reconstruction algorithm for nonsmooth surfaces (open problem 1, end of Section 35.2, p. 931).

## Depends on

- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [Local feature size and ε-samples of a surface](local-feature-size-and-epsilon-samples.md)

## Proof depends on

None.

## Expansion

A precise version needs a source specifying both the class of surfaces and how to sample near edges and corners. Dey warns that it is unclear which samples of a general nonsmooth or nonmanifold shape could reasonably be called dense, and explains why the smooth sampling model need not admit finite samples in this setting (opening of Section 35.3, pp. 931–932). In particular, where the local feature size vanishes, the usual $\varepsilon$-sample condition with $\varepsilon < 1$ cannot hold for a finite sample.

## Sources

- *The Open Problems Project*, problem 26, "Surface Reconstruction", numbered source file [Problems/P.000026](https://github.com/edemaine/topp/blob/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems/P.000026) at revision e82a6ed, also at <https://topp.openproblem.net/p26>: the statement, its origin with Amenta and Bern, its status and its partial results for the smooth case.
- J. S. B. Mitchell and J. O'Rourke, "Computational geometry column 42", *International Journal of Computational Geometry & Applications* 11 (2001), 573–582, problem 26; read in the version at <https://arxiv.org/abs/cs/0108021v1>.
- N. Amenta and M. Bern, "Surface reconstruction by Voronoi filtering", *Discrete & Computational Geometry* 22 (1999), 481–504, <https://doi.org/10.1007/PL00009475>: Section 7, the question on creases and corners, p. 503.
- N. Amenta, S. Choi, T. K. Dey and N. Leekha, "A simple algorithm for homeomorphic surface reconstruction", *Proceedings of the 16th Annual Symposium on Computational Geometry*, ACM, 2000, 213–222, <https://doi.org/10.1145/336154.336207>: Section 7, the goals that remain, p. 221.
- T. K. Dey, "Curve and surface reconstruction", Chapter 35 of *Handbook of Discrete and Computational Geometry*, 3rd edition, J. E. Goodman, J. O'Rourke and C. D. Tóth (editors), CRC Press, 2017; read in the preliminary version dated July 19, 2017, <http://www.csun.edu/~ctoth/Handbook/chap35.pdf>: open problem 1 at the end of Section 35.2, p. 931, and the opening of Section 35.3, pp. 931–932.
