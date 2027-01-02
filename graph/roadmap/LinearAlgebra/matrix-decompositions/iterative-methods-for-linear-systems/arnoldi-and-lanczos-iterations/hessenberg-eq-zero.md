# The Arnoldi matrix is upper Hessenberg

For the Arnoldi vectors $q_0, \dots, q_{k-1}$ (the normalized Gram–Schmidt vectors of the Krylov
vectors $r, Tr, \dots, T^{k-1} r$), $h_{ij} = \langle q_i, T q_j \rangle = 0$ whenever $i > j + 1$.
No linear independence of the Krylov vectors is needed: after a breakdown some $q_i$ are $0$ and the
statement still holds. The breakdown-free case of Trefethen and Bau, with linearly independent Krylov
vectors, is a special case.

## Sources

- L. N. Trefethen and D. Bau III, Numerical Linear Algebra, SIAM (1997), Lecture 33.
