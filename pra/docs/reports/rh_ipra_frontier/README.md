# Ordinary RH in iPRA after the word and determinant proofs

[Report index](../README.md) · [PDF](rh_ipra_frontier.pdf) · [Source](rh_ipra_frontier.tex) · [Earlier report](../rh_ipra_last_mile/README.md) · [Current proof ledger](../../../Derivations/GRH-CLAIMS.md#the-rh-milestone)

The report in `2a23c8401` reviews the proof through `d0a904f4e`,
with an update through `6ec4407de`. It proposes a way to construct
the local input of the determinant proof. The two ordinary queries
remain open. The final sections list the global family, rank and
simultaneous price estimates that a proof still requires.

## Keep the coefficient field until the Fourier sum is complete

Sections 4 and 5 explain a restriction on the
[rowwise comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaReducedProducts.lean).
In the example at 3, the first visible coefficient of a single form
over the scalar truncated ring has rank one. A nonzero linear reading
of the corresponding field pairing has rank four. Even the sum of
scalar fourth powers gives a symmetric matrix at the words with
multiplicities 3 and 1, whereas the required matrix is asymmetric.
The conditional Lean implications remain valid.

For a general construction, sum the rows over the residue field first.
Then take scalar coordinates of the result. The
[original jet](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaOriginalJet.lean)
interface allows a larger coefficient algebra and a distinguished
element X. Its degree factor uses the ramification index D. In a
presentation by powers of w + X one must recover X itself.

## Reproducing the finite checks

Run these commands from this directory with Lean 4.32 and Python 3.

```sh
lean lean/Euler.lean
lean lean/Frontier.lean
python3 -B tests/four_site.py -v
```

The two standalone files passed. Their eight axiom reports contain
only `propext`, `Classical.choice` and `Quot.sound` or subsets of those.
These are results in Lean's ambient logic. The two files in
[`outlines/`](outlines/) are proposals for the embedded project.
The original commit contains neither the audit archive nor the Python
scripts cited by the report. The [four-site test](tests/four_site.py)
here independently implements the calculations in sections 4, 5 and 8.

* For every nonzero row and all 80 nonzero linear readings over
  the field of order 81, the pairing has rank four. After summation
  the entries at (1,2) and (2,1) are 1 and 0 modulo 3.
* The powers of w + X have rank 32 modulo 3. Solving for X and the
  monic relation modulo 6561 gives X⁸ = 3 in the new basis.
* Expanding the five forms by ordered choices in the fifth cyclotomic
  ring reproduces all 35 degree-four words. The error is 3-integral.
  Four normalized reads are 4374 modulo 6561 and the rest are zero.
  Address 2508 has original coefficient −1/75 and packed X⁴ coefficient
  1836. A changed row of the actual family and its price are still needed.

## Local maps

The [polynomial action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/PolynomialMapAction.lean)
in the library now takes a certificate in the source derivative ring.
In the notation of section 6, write the rational map as A/B and the
multiplier of 2y + ax as C/B². For an odd map take A = V, B = P² and
C = P(J/α). The proof checks two differential identities before
weighting. This avoids cancellation of the speed in a finite ring.

For discriminant −7 the [degree-two calculation](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuadraticCertificate.lean)
uses ω = (1 + τ)/2. It is a separate example from the degree-seven
map at τ. The report's theta quotient also needs a logarithmic
identity. Existence and integrality of the seeds uniformly in the
discriminant remain open.
