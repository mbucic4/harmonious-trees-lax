# Harmonious labellings of sufficiently large trees

Every sufficiently large finite tree has a harmonious labelling. The threshold
is uniform over all maximum degrees. The proof gives no numerical value for
the threshold and leaves open the conjecture for all tree sizes.

## What the statements say

The [main theorem](concepts/Lax902677/Harmonious.lean) uses a finite simple
graph on an arbitrary vertex type. If the graph is a tree with at least
$N$ vertices and $m$ edges, its vertices can be labelled surjectively by
$\mathbb Z/m\mathbb Z$. Whenever two edges have equal endpoint sums, they
are the same unordered edge.

The [counting corollary](concepts/Lax902677/Multiplicities.lean) makes the
multiplicities explicit. There are $m+1$ vertices, so one label occurs twice
and each other label occurs once. The $m$ edges have distinct sums in a
group of order $m$, so each sum occurs exactly once.

Lax records statements as axioms in the concept package. The two
[annotated proof theorems](proofs/Lax902677Proofs/Results.lean) give
proofs with no concept assumptions. The counting proof uses the proved
main theorem directly. The underlying development in
[Conclusion](proofs/Lax902677Proofs/Conclusion.lean) does not import the
concept package.

## How the proof works

* [Main](proofs/Lax902677Proofs/Main.lean) reduces the theorem to two
  constructions. When the tree is far enough from a star, remove a leaf
  and label the remaining $m$ vertices bijectively modulo $m$ with distinct
  edge sums. Precisely one residue is missing among the sums. Give the
  deleted leaf that residue minus its parent's label.
* For a tree close to a star, removing the leaves at one vertex gives a
  bounded rooted tree. The [rooted construction](proofs/Lax902677Proofs/RootedInteger.lean)
  gives integer labels with root label zero. Once the modulus is large
  enough, reduce the labels modulo $m$ and restore the leaves. Their labels
  are also their edge sums.
* [Reduction](proofs/Lax902677Proofs/Core/Reduction.lean) proves the
  required rainbow labelling away from stars by considering a hypothetical
  sequence of counterexamples. If there are many nonleaves,
  [the dense case](proofs/Lax902677Proofs/Core/DenseLastCase.lean) splits
  according to the number of distinct parents of leaves. Otherwise, the
  [ordered leaf counts](proofs/Lax902677Proofs/Core/PaletteScales.lean)
  determine whether enough leaves remain outside a fixed set of parents.
  The [hub analysis](proofs/Lax902677Proofs/Core/HubProfile.lean) handles
  the case in which almost all leaves are concentrated at a few parents.
* [FiniteStatement](proofs/Lax902677Proofs/FiniteStatement.lean) and
  [Conclusion](proofs/Lax902677Proofs/Conclusion.lean) transfer the result
  from numbered vertices to arbitrary finite vertex types.

## Local verification

Use the [Lax CLI](https://laxarchive.org/contributing.html) from the
repository root. The manifest pins Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`.

```sh
npm install -g lax-archive@0.1.51
lax doctor
lax build . --replay
```

## Source and credit

This development formalizes Theorem 1.2 of *Graham–Sloane conjecture for
large trees*. The manuscript was simplified during verification. The
statement of Theorem 1.2 stayed the same. Its source file has SHA-256
`e3fe577b5a1e48571b7757f92e9b4db03e86f58293d22c2223c24e7ccf274ff1`.
The other main results of the manuscript, on unrestricted rainbow
bijections and linear integer span, are outside the scope of this submission.

Matija Bucic supplied the manuscript and directed the formalization.
ChatGPT contributed to the mathematical development. OpenAI Codex developed
the Lean proofs and adapted the
[original Lean project](https://github.com/mbucic4/harmonious-trees/tree/3dd4e043d4a14a2c6ddd94e9bfe1994491ae7e0c)
to the Lax environment.

The source is licensed under [Apache-2.0](LICENSE).
