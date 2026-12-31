# Rank quotient and the greedy algorithm on independence systems

Let $E$ be a finite set and let $\mathcal I$ be an [independence system](../../../../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/is-indep-system.md) on $E$, that is, a set of subsets of $E$ that contains $\emptyset$ and every subset of each of its members. The members of $\mathcal I$ are called independent. For $F \subseteq E$ let $r(F)$ be the largest and $\rho(F)$ the smallest number of elements of an independent subset of $F$ that is not contained in a larger independent subset of $F$. The rank quotient of $\mathcal I$ is

$$
q = \min \Bigl\{ \frac{\rho(F)}{r(F)} : F \subseteq E,\ r(F) > 0 \Bigr\},
$$

and $q = 1$ if $\emptyset$ is the only independent set.

Let $w \colon E \to [0, \infty)$ be a weight function, and write $w(F) = \sum_{e \in F} w(e)$ for $F \subseteq E$. The greedy algorithm goes through the elements of $E$ in an order of nonincreasing weight, starts with the empty set, and adds an element to the current set whenever the set stays independent. Let $G$ be the set that it returns. Then

$$
w(G) \ge q \cdot \max_{I \in \mathcal I} w(I).
$$

Moreover, for every independence system $\mathcal I$ on $E$ there are a weight function $w \colon E \to \{0, 1\}$ and an order of $E$ of nonincreasing weight for which equality holds.

## Expansion

Let $e_1, \dots, e_m$ be the order that is used, let $E_j = \{e_1, \dots, e_j\}$, and put $w(e_{m+1}) = 0$. The set $G \cap E_j$ is a maximal independent subset of $E_j$. So $|G \cap E_j| \ge \rho(E_j) \ge q\, r(E_j) \ge q\, |I \cap E_j|$ for every independent set $I$ and every $j$. Since $w(F) = \sum_{j=1}^m (w(e_j) - w(e_{j+1}))\, |F \cap E_j|$ for every $F \subseteq E$, with coefficients that are not negative, the bound follows. For the last claim, if there is a nonempty independent set, take a set $F$ at which the minimum in the definition of $q$ is attained, give the elements of $F$ weight $1$ and all others weight $0$, and begin the order with a maximal independent subset of $F$ that has $\rho(F)$ elements, followed by the rest of $F$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Korte and Hausmann and in that of Hausmann, Korte and Jenkyns for the bound by the rank quotient, compare the statement with them and give the places.

## Depends on

- [Independence system](../../../../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/is-indep-system.md)
- [Greedy algorithm on a matroid](../../../../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/matroid-greedy.md), for the greedy algorithm with an oracle for independence

## Proof depends on

None.

## Related topics

- [Rado–Edmonds theorem](../../../../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/greedy-optimal-iff-exists-matroid.md)
- [p-systems](../../../../ComputerScience/greedy-algorithms-and-matroids/matroid-union-and-p-systems/p-systems.md)

## Sources

- B. Korte and D. Hausmann, "An analysis of the greedy heuristic for independence systems", *Annals of Discrete Mathematics* 2 (1978), 65–74 (not read; unverified).
- D. Hausmann, B. Korte and T. A. Jenkyns, "Worst case analysis of greedy type algorithms for independence systems", *Mathematical Programming Study* 12 (1980), 120–131 (not read; unverified).
- T. A. Jenkyns, "The Efficacy of the Greedy Algorithm", Proceedings of the 7th Southeastern Conference on Combinatorics, Graph Theory and Computing, 1976 (not read; unverified).
