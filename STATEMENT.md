# Problem and proof correspondence

**JSP-000675** · [Official entry](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0601-0700.md#JSP-000675) · [Erdős 819](https://www.erdosproblems.com/819) · [Erdős and Freud, On sums of a Sidon-sequence, p. 204](https://doi.org/10.1016/0022-314X(91)90083-N)

This is a proposed statement for review. The precise mathematical target is the maximum in equation (1.1) and Theorem 1.1 of the [paper](paper/Sumsets.pdf#page=1). The [reference formulation, lines 73–82](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/ErdosProblems/819.lean#L73-L82) leaves the answer open. The formal proof fills it with the real function N/2. No formal-conjecture module is imported.

| Mathematical requirement | Checked realization |
| --- | --- |
| Every sufficiently large positive integer, with no restriction to a subsequence | Natural N tends to infinity through the atTop filter. The value at zero has no bearing on the limit. |
| Exactly floor of the square root of N elements of [1,N] | powersetCard (Nat.sqrt N) (Icc 1 N). The family is nonempty and Truncated.attained proves attainment. |
| Distinct two-term sums including repetition, truncated at the inclusive endpoints | Finset pointwise addition, intersection with Icc 1 N and then cardinality. No order or multiplicity weight remains. |
| Maximum and sharp asymptotic | [Truncated.erdos_819](TruncatedSums.lean#L80-L84) expands the supremum and states asymptotic equivalence to N/2. [Truncated.limit_half](TruncatedSums.lean#L86) gives the equivalent limit of the ratio to N. |

There is a single target, with no additional assumptions, missing cases or number-theoretic restrictions on N. All divisions in the limiting expression are in the reals. [Check.lean](Check.lean) applies the result directly to the expanded expression.

## Argument

1. [Deficit.lean](Deficit.lean) counts twice the lost unordered pairs, proves monotonicity, gives an upper bound and adjusts the exact size by thinning or padding.
2. [Progressions.lean](Progressions.lean) proves the needed bounds in Lemma 3.2. A low residue fixes the chosen pair of distinct rows. Coprime strides recover the two point indices.
3. [Bounds.lean](Bounds.lean) brackets every large width and proves a bound with error linear in the auxiliary parameter. It uses a looser numerical constant than the manuscript, sufficient for exactly the same limit.
4. [TruncatedSums.lean](TruncatedSums.lean) supplies the finite cyclic input from Discovery Lab, lets the error tend to zero and concludes the asymptotic with no assumptions.

[Interval.lean](Interval.lean) checks how the stronger interval construction implies the answer. The manuscript alone supplies the Jacobi-sum argument for Theorem 1.2. No separate result about problem 840 or any sharper error term is offered for verification.
