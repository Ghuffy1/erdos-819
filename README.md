# Quasi-Sidon sets and the truncated sumset problem of Erdős and Freud

[Paper](paper/Sumsets.pdf) · [Source](paper/Sumsets.tex) · [Statement](STATEMENT.md) · [Proof](TruncatedSums.lean) · [Reproduction](REPRODUCE.md) · [Contributions](AUTHORS.md)

**Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer** contributed equally to this project. Grant Huffman ([Ghuffy1](https://github.com/Ghuffy1)) is the designated repository owner and submitting contributor.

For [Erdős problem 819](https://www.erdosproblems.com/819), also listed as [JSP-000675](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0601-0700.md#JSP-000675), the maximum number of distinct sums in the original interval satisfies

$$
\max_{\substack{A\subseteq\{1,\ldots,N\} \\ |A|=\lfloor\sqrt N\rfloor}}
|(A+A)\cap\{1,\ldots,N\}| \sim N/2 .
$$

The paper gives two arguments. Sections 2–3 prove the result by replacing residues of a finite cyclic construction with ordinary arithmetic progressions. Their pairwise coprime steps allow the two indices to be recovered from an integer sum. Sections 4–7 give an interval construction using Jacobi sums and induced matchings.

**Formal result.** The main unconditional declaration is `Truncated.erdos_819` in [TruncatedSums.lean](TruncatedSums.lean). It proves Theorem 1.1 using Sections 2–3. It uses [Discovery Lab’s finite theorem](vendor/DiscoveryLab/Seed819.lean) with full source, and proves the progression construction and limit separately. The analytic construction of Theorem 1.2 is a written proof. [Interval.lean](Interval.lean) checks its implication for Theorem 1.1 and supplies no premise of the main declaration.

## Check the proof

Use a clean checkout and the pinned compiler. Setup, dependency versions, the explicit target and interpretive checks appear in [REPRODUCE.md](REPRODUCE.md).

```sh
lake exe cache get
lake build
lake env lean -j1 -s 65536 Check.lean
lake env lean -j1 -s 65536 Inspect.lean
```

## Prior work

[Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/issues/1366#issuecomment-7639013117) made a full written proof available on 11 December 2026. [Discovery Lab](https://github.com/yukari-C-byte/erdos-problem-819/releases/tag/v1.0.0) released an earlier full formalization on 12 December 2026. This project presents an alternative argument for the same asymptotic. The four contributors make no assertion of first solution or first formalization. See [source credits and terms](NOTICE.md) and [earlier build record](CHECKPOINT.md).
