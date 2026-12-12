Local packaging note. Original text from [Discovery Lab](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/LICENSE.md). Relative links to material outside the included subset now point to the original edition. The included source files and licensing terms are unchanged.

# Licenses and attribution

The following terms for new material take effect on authorized public release by Discovery Lab. Existing licenses on inherited work remain in force.

## Manuscript and documentation

Discovery Lab makes the project-owned manuscript, PDF, LaTeX and bibliography, reader documentation, theorem correspondence, verification records and checksums available under [Creative Commons Attribution 4.0 International](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/licenses/CC-BY-4.0.txt) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). Attribute this work to **Discovery Lab**. See [citation details](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/CITATION.md).

## Software and configuration

The project-owned Lean and Python source, including the build and verification programs, and repository and toolchain configuration are distributed under the [Apache License, Version 2.0](licenses/Apache-2.0.txt).

## Earlier work and separate rights

GPT Astra, *A Continuous Variational Principle for Restricted Additive 2-Bases*, Discovery Lab, [version 1.1.0](https://github.com/yukari-C-byte/restricted-additive-2-bases/tree/e8da321f8ee2505bd352d2613b3c4c3cf797f0ca), provides the following material. The attribution wording in the [verbatim license notice](licenses/UPSTREAM.md.txt) applies to that earlier work. Its original links resolve from the root of the earlier repository.

* Model.lean, the 34 modules under ROCore and lean-toolchain come from the earlier lean directory under Apache-2.0. Discovery Lab edited only the comments in Blocks, Discount, FactorialTransfer, Operators, Recovery, Specialization and Transfer. Each of these files carries a change notice. The remaining inherited modules and toolchain pin are unchanged. The [version record](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/VERSION.json) gives source paths and hashes before and after those edits.
* The Lake manifest adapts the package identity and preserves the nine dependency pins. The [audit program](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/Audit.lean) adapts the earlier [dependency traversal](https://github.com/yukari-C-byte/restricted-additive-2-bases/blob/e8da321f8ee2505bd352d2613b3c4c3cf797f0ca/verification/TraceDependencies.lean) under Apache-2.0. Its header describes the changes. The clean build and verification programs also adapt the checks in that work.
* The exposition, theorem descriptions and documentation draw on the earlier CC BY 4.0 manuscript and documentation. They have been rewritten for Problem 819. The [source account](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/CREDITS.md) and [theorem table](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/THEOREMS.md) give the attribution and changes.
* The PDF embeds fonts from Latin Modern and AMS Fonts. See the notices for [Latin Modern](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/licenses/Latin-Modern.txt) and [AMS Fonts](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/licenses/AMSFonts.txt).

The Lean toolchain and the nine external packages are obtained separately. [Dependency records](https://github.com/yukari-C-byte/erdos-problem-819/blob/485d1caace261acf19ab143928c54c26f7fd44c0/DEPENDENCIES.json) identify the pinned revisions, license links and package LICENSE digests. The cited works and all third-party materials retain their own terms.
