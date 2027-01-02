# Convergents of a continued fraction and their determinant formula

Let $K$ be a field, let $b_0 \in K$, and let $(a_n)_{n \ge 1}$ and $(b_n)_{n \ge 1}$ be sequences in $K$. They are the partial numerators $a_n$ and the partial denominators $b_n$ of the continued fraction

$$
b_0 + \cfrac{a_1}{b_1 + \cfrac{a_2}{b_2 + \cfrac{a_3}{b_3 + \cdots}}} .
$$

Its numerators $A_n$ and denominators $B_n$, for $n \ge -1$, are the elements of $K$ defined by $A_{-1} = 1$, $A_0 = b_0$, $B_{-1} = 0$, $B_0 = 1$ and

$$
A_n = b_n A_{n-1} + a_n A_{n-2} , \qquad B_n = b_n B_{n-1} + a_n B_{n-2} \qquad (n \ge 1) .
$$

If $n \ge 0$ and $B_n \ne 0$, then $A_n / B_n$ is called the $n$-th convergent of the continued fraction.

Then the following holds for every $n \ge 0$.

1. (Determinant formula.) With the empty product $1$ for $n = 0$,

    $$
    A_{n-1} B_n - A_n B_{n-1} = (-1)^n a_1 a_2 \cdots a_n .
    $$

    In particular, if $n \ge 1$ and $B_{n-1}$ and $B_n$ are nonzero, then

    $$
    \frac{A_n}{B_n} - \frac{A_{n-1}}{B_{n-1}} = \frac{(-1)^{n-1} a_1 a_2 \cdots a_n}{B_{n-1} B_n} .
    $$

2. (Value of the finite continued fraction.) Suppose that $t_0, t_1, \dots, t_n \in K$ satisfy $t_n = b_n$, $t_k \ne 0$ for $1 \le k \le n$, and $t_{k-1} = b_{k-1} + a_k / t_k$ for $1 \le k \le n$. Then $B_n = t_1 t_2 \cdots t_n \ne 0$ and $A_n / B_n = t_0$. So for $n \ge 1$ the $n$-th convergent is the value of

    $$
    b_0 + \cfrac{a_1}{b_1 + \cfrac{a_2}{\ddots + \cfrac{a_n}{b_n}}} ,
    $$

    computed from the last fraction to the first, whenever no denominator $t_k$ with $1 \le k \le n$ in this computation is zero; for $n = 0$ it is $b_0$.

## Expansion

*The determinant formula.* For $n = 0$ the left side is $A_{-1} B_0 - A_0 B_{-1} = 1$. For $n \ge 1$ insert the recurrences for $A_n$ and $B_n$. The terms with $b_n$ cancel, and

$$
A_{n-1} B_n - A_n B_{n-1} = a_n \bigl( A_{n-1} B_{n-2} - A_{n-2} B_{n-1} \bigr) = - a_n \bigl( A_{n-2} B_{n-1} - A_{n-1} B_{n-2} \bigr) .
$$

Induction on $n$ gives the formula, and division by $-B_{n-1} B_n$ gives the difference of the convergents.

*The value.* For $n = 0$ we have $t_0 = b_0 = A_0$ and $B_0 = 1$. Let $n \ge 1$ and put, for $1 \le k \le n$,

$$
N_k = t_k A_{k-1} + a_k A_{k-2} , \qquad D_k = t_k B_{k-1} + a_k B_{k-2} .
$$

Since $t_n = b_n$, we have $N_n = A_n$ and $D_n = B_n$. For $1 \le k < n$ insert $t_k = b_k + a_{k+1} / t_{k+1}$. This gives $N_k = A_k + (a_{k+1} / t_{k+1}) A_{k-1}$, so $N_{k+1} = t_{k+1} N_k$, and in the same way $D_{k+1} = t_{k+1} D_k$. Moreover $N_1 = t_1 b_0 + a_1 = t_1 t_0$ and $D_1 = t_1$. Hence $A_n = t_0 t_1 \cdots t_n$ and $B_n = t_1 \cdots t_n$, which is nonzero.

This is the proof, and it is not part of the statement.

- Source-check: look in Lorentzen and Waadeland's book for the recurrence relations of the numerators and denominators and for the determinant formula, compare the statement with them and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Lorentzen and H. Waadeland, *Continued Fractions with Applications*, Studies in Computational Mathematics 3, North-Holland, 1992 (not read; unverified).
