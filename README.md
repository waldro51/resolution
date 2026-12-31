# Strict log resolution over F-finite fields

This repository focuses on one theorem from the **Resolution** Lean project.
The entry point is
[`Desingularization.logResolutionFFiniteField`](Desingularization/Main.lean).

## Credit and provenance

The theorem and its original Lean proof come from the
[Resolution archives](https://www.math.ias.edu/~bhatt/resolutions/).
**Bhargav Bhatt and János Kollár** shared the archives on 6 December 2026
with permission from the anonymous contributor who sent them the code with permission to share with the mathematical community.
Bhatt and Kollár make no claim to mathematical authorship of the results.

**Joe Waldron** prepared this adaptation with assistance from **OpenAI Codex**.
The changes include isolating the F-finite field case, simplifying parts of
the proof, consolidating modules, reducing imports, and porting the code to
Lean 4.37.0-rc1. The theorem statement and the definitions it uses are
unchanged from the original files.  The purpose is to more efficiently compile the independent formalization of BCHM in characteristic p>>0.  Joe Waldron acknowledges a grant of access from OpenAI's ChatGPT for Acadeimc Researchers program. 

The formalization builds on [Lean](https://lean-lang.org/) and the work of
the [Mathlib community](https://github.com/leanprover-community/mathlib4).

## The theorem

Let $k$ be a field of positive characteristic with finite Frobenius. Let $X$
be a reduced, separated scheme of finite type over $k$, and let $B$ be a
closed subset with empty interior containing the singular locus of $X$.

There is a proper blowup $\pi \colon W \to X$ with center supported in $B$
such that $W$ is regular and the reduced inverse image of $B$ has strict
normal crossings. The morphism is an isomorphism over the entire locus
where $B$ already has strict normal crossings.

The [formal statement](Desingularization/Statements.lean) specifies the
conditions on the center and the boundary. One change in this version is
the [passage from integral to reduced schemes](Desingularization/LogResolution/FFiniteResolution/FiniteFrobeniusLogResolution/ReducedLogResolution.lean).
On each irreducible component, the center is chosen to contain its
scheme-theoretic intersection with the union of the other components.
Extending the center ideals by zero and taking their sum gives a single
blowup whose source is the disjoint union of the component resolutions.

## Build and inspect the proof

Install [Elan](https://github.com/leanprover/elan) and run these commands
from the repository root. The first downloads cached Mathlib files.

```sh
lake exe cache get
lake build +Desingularization
```

The [toolchain](lean-toolchain) and [package manifest](lake-manifest.json)
pin the versions used by this project. After building, open a Lean file in
the project with the following commands to inspect the theorem and its axioms.

```lean
import Desingularization

#check Desingularization.logResolutionFFiniteField
#print axioms Desingularization.logResolutionFFiniteField
