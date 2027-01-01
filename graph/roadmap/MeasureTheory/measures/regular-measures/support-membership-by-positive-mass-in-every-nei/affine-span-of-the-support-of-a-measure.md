# The affine span of the support of a measure

Let $n\ge0$ be an integer, let $\mu$ be a Borel measure on $\mathbb R^n$ and let $A$ be the affine span of its support, the set of points every neighbourhood of which has positive $\mu$-measure. The empty set counts as an affine subspace, and it is the affine span of the empty set. Then $\mu(\mathbb R^n\setminus A)=0$, and every affine subspace $B$ of $\mathbb R^n$ with $\mu(\mathbb R^n\setminus B)=0$ contains $A$. Thus $A$ is the smallest affine subspace of $\mathbb R^n$ whose complement is $\mu$-null. For $\mu=0$ the support and $A$ are empty.

See [Positive mass in every neighbourhood](positive-mass-in-every-neighbourhood.md) for the support of a measure, [Affine span of a set](../../../../LinearAlgebra/affine-spaces/affine-subspaces/affine-span-of-a-set.md) for the affine span and [A subset closed under scaled differences](../../../../LinearAlgebra/affine-spaces/affine-subspaces/a-subset-closed-under-scaled-differences.md) for affine subspaces.

## Proof sketch

The space $\mathbb R^n$ is hereditarily Lindelöf, so [the complement of the support is $\mu$-null](support-of-a-measure-is-conull.md). Since $A$ contains the support, the complement of $A$ is $\mu$-null too. Let $B$ be an affine subspace with $\mu(\mathbb R^n\setminus B)=0$. Affine subspaces of a finite-dimensional normed space are closed, so $B$ is closed and [contains the support](closed-conull-sets-contain-the-support.md). As $A$ is the smallest affine subspace that contains the support, $A\subseteq B$.

## Sources

- The result is derived here.
