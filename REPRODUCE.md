# Reproduce Erdős 819

Use the full commit selected in the contribution record, on branch `main`. The project root contains [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). Preserve source bytes and use the pinned versions. The build requires Git, the Lean distribution and its matching Lake, and access to the pinned packages or their prepared local copies.

## Clean checkout

For a local checkout, give PROOF_REPOSITORY the path to the original repository and PROOF_COMMIT the full 40-character proof revision from the contribution record. A published clone URL works in the same command.

```sh
git -c core.autocrlf=false clone --branch main "$PROOF_REPOSITORY" review-819
cd review-819
git checkout --detach "$PROOF_COMMIT"
git merge-base --is-ancestor "$PROOF_COMMIT" refs/remotes/origin/main
git rev-parse HEAD
git status --porcelain
sha256sum -c SHA256SUMS
lean --version
lean --githash
lake --version
```

The expected compiler is Lean 4.19.0, revision `6caaee842e9495688c1567e78c0e68dbb96942aa`. Mathlib is at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All nine external dependencies are fixed in the manifest. The source of the imported finite construction is included. See [NOTICE.md](NOTICE.md).

## Prepare and build

With the correct Elan toolchain or a matching standalone distribution on PATH, use the standard cache setup. In an offline environment with all nine packages checked out at their exact revisions and their external build products installed, start at `lake build`. The project requires no input data, secret keys or generated source files. A fresh clone begins without project build products.

```sh
lake exe cache get
lake build
lake build +TruncatedSums
lake env lean -j1 -s 65536 TruncatedSums.lean
lake env lean -j1 -s 65536 Check.lean
lake env lean -j1 -s 65536 Inspect.lean
git diff --exit-code HEAD
git status --porcelain
```

The target is **Truncated.erdos_819** at [TruncatedSums.lean](TruncatedSums.lean#L80-L84). [Check.lean](Check.lean) checks the expanded answer, its quotient limit and the separate interval implication. It issues the command `#print axioms Truncated.erdos_819`. Expect

```text
'Truncated.erdos_819' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Inspect.lean](Inspect.lean) checks the presence of the finite theorem, decoding and loss arguments. It rejects unexpected axioms, use of the previous limit proof, and a dependency on the input-dependent interval implication. Inspect the compiler exit code as well as the printed declarations. No unfinished challenge file is imported.

ProofWidgets at the pinned revision uses the [v0.0.57 release](https://github.com/leanprover-community/ProofWidgets4/releases/tag/v0.0.57), including the JavaScript cache. On Windows prefer a short path and preserve line endings. Existing linter warnings in the included finite construction can be distinguished from errors by path and exit code.
