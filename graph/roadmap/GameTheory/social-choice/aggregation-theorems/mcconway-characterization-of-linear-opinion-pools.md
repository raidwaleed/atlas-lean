# McConway's characterization of linear opinion pools by marginalization and zero preservation on at least three outcomes

Let $\Omega$ be a finite set with at least three elements and let $n \ge 1$. For an algebra $\mathcal A$ of subsets of $\Omega$ let $\Delta(\mathcal A)$ be the set of probability measures on $\mathcal A$. A *family of pooling operators* consists of a map $T_{\mathcal A} \colon \Delta(\mathcal A)^n \to \Delta(\mathcal A)$ for every algebra $\mathcal A$ of subsets of $\Omega$. It takes the opinions $P_1, \dots, P_n$ of $n$ people to one opinion of the group. The family

- has the *marginalization property* if, for all algebras $\mathcal B \subseteq \mathcal A$ and all $P_1, \dots, P_n \in \Delta(\mathcal A)$,

    $$
    T_{\mathcal B}(P_1|_{\mathcal B}, \dots, P_n|_{\mathcal B}) = T_{\mathcal A}(P_1, \dots, P_n)|_{\mathcal B} ;
    $$

- has the *zero preservation property* if, for every algebra $\mathcal A$, all $P_1, \dots, P_n \in \Delta(\mathcal A)$ and every $A \in \mathcal A$ with $P_1(A) = \dots = P_n(A) = 0$, also $T_{\mathcal A}(P_1, \dots, P_n)(A) = 0$.

Then the family has these two properties if and only if there are real numbers $w_1, \dots, w_n \ge 0$ with $w_1 + \dots + w_n = 1$ such that

$$
T_{\mathcal A}(P_1, \dots, P_n) = \sum_{i=1}^n w_i P_i
$$

for every algebra $\mathcal A$ of subsets of $\Omega$ and all $P_1, \dots, P_n \in \Delta(\mathcal A)$.

## Expansion

Linear pools have the two properties. Conversely, apply the marginalization property to the algebra $\{\emptyset, A, \Omega \setminus A, \Omega\}$: the pooled probability of a set $A$ with $\emptyset \neq A \neq \Omega$ is a function $g_A$ of the vector $(P_1(A), \dots, P_n(A))$. Additivity on two disjoint nonempty sets whose union is not $\Omega$, with zero preservation, shows that $g_A$ is the same function $g$ for all these sets $A$, because $\Omega$ has at least three elements, and that $g(x + y) = g(x) + g(y)$ whenever $x$, $y$ and $x + y$ lie in $[0, 1]^n$. A nonnegative additive function of this kind is linear with nonnegative coefficients, and the coefficients add up to $1$ because $g_A$ and $g_{\Omega \setminus A}$ give complementary probabilities. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in McConway's article for the characterisation of linear opinion pools by the marginalization property and the zero preservation property, compare the statement with it, also for which sets of events it is stated, and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. J. McConway, "Marginalization and linear opinion pools", *Journal of the American Statistical Association* 76(374), 1981, 410–414 (not read; unverified).
