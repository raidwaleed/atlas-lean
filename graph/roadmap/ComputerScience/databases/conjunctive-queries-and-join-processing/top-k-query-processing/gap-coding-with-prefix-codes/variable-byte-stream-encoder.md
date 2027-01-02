# Variable-byte encoding of a list of positive integers

Let $G=(g_1,\ldots,g_m)$ be a finite list of positive integers, with $m\ge 0$.
Write $\mathrm{vbEncode}(g)$ for the [variable-byte codeword](variable-byte-code.md)
of a positive integer $g$. The stream encoder concatenates these byte lists in
input order, without separators:

$$
\mathrm{vbEncodeList}(G)=\mathrm{vbEncode}(g_1)\cdots\mathrm{vbEncode}(g_m).
$$

For $m=0$ the result is the empty byte list.

See the [positive-gap stream decoder](variable-byte-positive-gap-decoder.md).

## Sources

- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 20 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.1, Figure 5.8 (`VBENCODENUMBER`, `VBENCODE`, `VBDECODE`) and Table 5.4, pp. 96–98 (not read; unverified).
