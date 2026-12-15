# Polynomial arithmetic on base-`p` words

Back to [Algebra](../README.md).

A word encodes coefficients as digits, with the constant coefficient first. At width `N`, multiplication discards terms of degree at least `N`. A monic polynomial of degree `d` is specified by its lower word `D < p^d`. All statements about the programs are proved in object iPRA.

- [Coefficient operations](PolyOps.lean), [convolution](Convolution.lean) and [ring laws](PolyRing.lean) support [degree bounds](MonicDegree.lean).
- [Long division](PolyDivide.lean) and [uniqueness](DivUnique.lean) give [residue arithmetic](ResidueMod.lean) and [inversion modulo an irreducible](InverseSearch.lean).
- [Divisibility](PacketDivides.lean), [transfer through a quotient](ScanTransfer.lean) and [survival through the scan](ScanSurvival.lean) prove the [degree bound for distinct irreducible factors](FactorCount.lean).
- [Reading the coefficient word](RootDegreeReading.lean) specializes the [factor bound to `X^m − 1`](CyclotomicWord.lean).

The programs use the [Riemann packet arithmetic](../../AnalyticNumberTheory/Riemann/README.md#packet-arithmetic). These files retain the packet proofs’ namespace `LeanProofs.IPRA.AnalyticNumberTheory.GRH` for existing callers. They import no modules from the GRH proof.

See the [algebra catalog](../MODULES.md) for individual lemmas.
