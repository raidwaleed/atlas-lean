# Variable-byte encoding of one positive integer

For a positive integer $x$, the variable-byte codeword $\mathrm{vbEncode}(x)$ is a
list of bytes (integers from $0$ to $255$). Each byte carries a base-$128$ digit
in its low seven bits. The high bit marks the end of the word.

For a nonnegative integer $n$, write $D(n)$ for its digits in order from most to
least significant. For $n < 128$ take the one-entry list $(n)$, including $(0)$
for zero. Otherwise append $n\bmod 128$ to $D(\lfloor n/128\rfloor)$.

If $D(x)=(d_1,\ldots,d_k)$ with $k\ge 1$, leave the first $k-1$ digits unmarked
and set the high bit of the last digit:

$$
\mathrm{vbEncode}(x)=(d_1,\ldots,d_{k-1},128+d_k).
$$

In particular, for $1\le x < 128$ the entire word is the single byte $128+x$.

For lists of positive integers see the [stream encoder](variable-byte-stream-encoder.md).
For reading whole streams see the [raw decoder](variable-byte-raw-stream-decoder.md)
and the [positive-gap decoder](variable-byte-positive-gap-decoder.md).

## Remarks

The following properties are separate from the definition. For $x\ge 1$ the
encoding has no leading zero byte. If the [single-codeword decoder](variable-byte-single-codeword-decoder.md)
reads $x$ from the front of a byte list, the canonical word $\mathrm{vbEncode}(x)$
is no longer than the prefix it consumed.

## Sources

- D. Lemire and L. Boytsov, *Decoding billions of integers per second through vectorization*, Software: Practice and Experience 45(1) (2015) (not read; unverified); read in arXiv:1209.2137v7 (30 January 2021), Section 2.4, p. 4 (<https://arxiv.org/pdf/1209.2137v7>; 7-bit payloads with high bit $0$ on non-final bytes and $1$ on the final byte; the paper's worked example writes the two bytes in little-endian order).
- G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*, ACM Computing Surveys 53(6), Article 125 (2021) (not read; unverified); read in arXiv:1908.10598v2 (3 August 2020), Section 2.9, p. 10 (<https://arxiv.org/pdf/1908.10598v2>; describes Variable-Byte with 7-bit payloads and reversed continuation-bit polarity, $1$ to continue and $0$ to terminate).
- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 20 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.1, Figure 5.8 (`VBENCODENUMBER`, `VBENCODE`, `VBDECODE`) and Table 5.4, pp. 96–98 (not read; unverified).
