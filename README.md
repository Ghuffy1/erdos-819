# Erdős 819 · formal proof and verification

Private research copy, 12 December 2026. The mathematical manuscript is separate. This project contains a complete, unconditional proof of its Theorem 1.1 by the arithmetic-progression argument in Sections 2 and 3. The source of the finite input is identified below.

## Statement and scope

**Problem** [Erdős 819](https://www.erdosproblems.com/819) · [JSP-000675](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0601-0700.md#JSP-000675).

**Main declaration** [Truncated.erdos_819](TruncatedSums.lean) states the maximum directly, with the answer N/2 in the reals. It has no hypotheses, free parameters or exceptional branches. [Check.lean](Check.lean) independently spells out both equivalent conclusions. The proof uses Lean 4.19.0 and the revisions recorded in the manifest.

- N ranges over all natural numbers tending to infinity. The value at zero does not affect the assertion.
- The finite interval Icc 1 N consists of the positive integers at most N. Nat.sqrt N is the floor of the nonnegative square root. Finset.powersetCard enforces exactly this cardinality.
- Pointwise addition forms a sumset including equal summands. Intersection precedes counting, so duplicates count once and sums above N drop out.
- The supremum is a maximum, by Truncated.attained. Asymptotic equivalence to N/2 means a ratio tending to one. Truncated.limit_half gives the equivalent quotient limit.
- The expression agrees with the [formal question](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/ErdosProblems/819.lean). The proof imports no conjecture file, answer placeholder or assumed solution.

## Mathematical dependencies

| Source | Content |
| --- | --- |
| [Deficit.lean](Deficit.lean) | Maximum attainment, monotonicity of twice the deficit, the pair bound, exact sizing and the truncation estimate. |
| [Progressions.lean](Progressions.lean) | Pairwise coprime strides, injectivity for each retained residue sum, and the two inequalities needed from Lemma 3.2. |
| [Bounds.lean](Bounds.lean) | All-width bracketing, the integer-square-root estimates and an explicit lower bound of (1 − 132δ)N/2. The constant is deliberately loose and disappears in the limit. |
| [TruncatedSums.lean](TruncatedSums.lean) | The finite input, passage to the limit, and exact expanded question. |
| [Interval.lean](Interval.lean) | Theorem 1.2 implies Theorem 1.1, including both floor operations. This separate implication takes an interval family as input. The analytic proof of Theorem 1.2 in Sections 4–7 is written mathematics. The unconditional proof of Theorem 1.1 has no dependency on that implication. |
| [Inspect.lean](Inspect.lean) | Separate diagnostic of dependencies and axioms. It is outside all proof modules. |

The finite input is [Discovery Lab, Proposition 2.2](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/paper/main.tex), declaration [E819.seed](vendor/DiscoveryLab/Seed819.lean). Its differently coloured endpoints are distinct. The new progression argument uses only that fact and the two size bounds. The original authors' modules Limit and Final are excluded. The project does not use their proof of the all-width limit.

The 41 source modules under vendor/DiscoveryLab are unmodified and come from Discovery Lab commit 485d1caace261acf19ab143928c54c26f7fd44c0, including the earlier work of GPT Astra and Discovery Lab on restricted additive 2-bases. See [upstream attribution](vendor/DiscoveryLab/LICENSE.md), the [original notice](vendor/DiscoveryLab/licenses/UPSTREAM.md.txt) and the [Apache 2.0 license](vendor/DiscoveryLab/licenses/Apache-2.0.txt). The toolchain pin is unchanged. The local library configuration and package name differ, preserving the nine dependency revisions. OpenAI Codex developed the new formalization and performed the local checks. Prior mathematical work also includes [C. Davis](https://github.com/1337isnot1337/solved-conjectures/tree/a86ffb2afdd3490c3ea73829e9b96f75854173a8/research/erdos-819-quasi-sidon/sharp).

## Reproduction

Use a clean working tree, the toolchain specified by lean-toolchain and the supplied lake-manifest.json. Keep line endings intact. With the pinned packages and their build products available, run the following from this directory.

    lean --version
    lean --githash
    lake build
    lake env lean -j1 -s 65536 Check.lean
    lake env lean -j1 -s 65536 Inspect.lean

For a new environment the standard dependency cache command is `lake exe cache get`. This downloads public dependencies. The publisher's [setup notes](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/REPRODUCE.md) cover these same dependency revisions and the ProofWidgets release. No generated object files are included. No package update is needed.

The exact test workspace used local package path overrides for the pinned dependency copies. The build succeeded and both checks ran. The direct compiler replay of the main theorem used a fresh output directory and a search path containing only that directory, the toolchain and prebuilt external dependencies. All 41 third-party objects in this replay matched the publisher's inventory. Upstream linter warnings are reproduced in the logs.

See [verification summary](verification/RESULTS.md), [endpoint and diagnostic output](verification/endpoint.txt), [Lake transcript](verification/lake.txt) and [direct build](verification/rebuild.txt). SHA256SUMS covers all delivered project files other than the checksum list itself and version-control metadata.

## Attribution and prize limits

This private record makes no first-solution or first-formalization claim. Discovery Lab's earlier formalization of the same endpoint was publicly released. The present work uses its finite theorem with attribution. A local build does not establish public priority, official verification, or entitlement to an award. The [official participation process](https://www.hejustinsun.com/prize/participation) requires independently verifiable history and authorship for a claim. Nothing was submitted or published.

