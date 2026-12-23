# Packed finite algebras

Back to [finite algebras](README.md).

## Packed

| Module | Packet | Theorems |
|---|---|---|
| [`PackedMinor`](Packed/PackedMinor.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Constructs and reads the original and scalar-identity columns of the selected augmented Hecke minor from packed residue words. |
| [`PackedProducts`](Packed/PackedProducts.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Decodes the product tensor from the same packed residue basis and proves readback for the actual modular product. |
| [`RawResidueInput`](Packed/RawResidueInput.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Reads the exact residue coordinate of every raw input ordinal from one common packed word. |
| [`SelectedDeterminant`](Packed/SelectedDeterminant.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Runs the exact residue-algebra determinant on the selected original augmented columns decoded from the native packed words. |
| [`QuotientWitness`](Packed/QuotientWitness.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Checks the exact residue quotient equation for a supplied bounded packed candidate and reads it back in the original basis. |
| [`QuotientSearch`](Packed/QuotientSearch.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Computes the bounded search for a selected augmented minor and quotient word satisfying the exact original finite residue test. |
| [`ResidueUnitSearch`](Packed/ResidueUnitSearch.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Computes the unit coordinate word by bounded search using the original packed residue multiplication tensor. |
| [`ResidueUnitLaws`](Packed/ResidueUnitLaws.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Extends the actual elementary-vector unit certificate to any live right vector coordinate in iPRA. |
| [`ResidueUnitReading`](Packed/ResidueUnitReading.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Identifies the computed word with one in a realized algebra over independent residue basis elements. |
| [`UnitScalarReadback`](Packed/UnitScalarReadback.lean) | [Primitive scalar readback](PrimitiveScalarReadback.lean) | Theorem `integral_of_unit_agreement` derives integrality at p from the bounded unit and vector agreement tests in any positive basis width. Multiplying by the first basis vector supplies the primitive coordinate. |

## Pivot

| Module | Packet | Theorems |
|---|---|---|
| [`PivotQuotient`](Pivot/PivotQuotient.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Searches the exact finite quotient words for one original residue column relative to a proposed pivot and verifies every component. |
| [`PivotMatrix`](Pivot/PivotMatrix.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Compiles the original column update and proves in iPRA that the accepted quotient clears each nonpivot coordinate. |
| [`NegativeWord`](Pivot/NegativeWord.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Negation scales each digit by the residue of minus one. The negative quotient of a zero target vanishes for every pivot. |
| [`PivotPermutation`](Pivot/PivotPermutation.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Computes an outside-column mismatch and proves in iPRA that every genuine nonidentity term has a zero factor. |
| [`PivotPermutationProduct`](Pivot/PivotPermutationProduct.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Proves zero in every output coordinate of the literal retained nonidentity pivot product inside iPRA. Computes the identity sign and reduces the literal residue determinant to the sole identity-permutation product inside iPRA. |
| [`PivotIdentity`](Pivot/PivotIdentity.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Computes the original pivot determinant in each live coordinate as the original scaled unit, given the exact local unit equations. |
| [`PivotUnitReading`](Pivot/PivotUnitReading.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Discharges all three packed unit-product equations from the existing certificate and computes the original chosen-pivot determinant with the searched unit. |

## Symmetric powers

| Module | Packet | Theorems |
|---|---|---|
| [`AssignmentHistogram`](SymmetricPower/AssignmentHistogram.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Runs the exact base-k assignment histogram test, and verifies its open iPRA readback and standard equivalence for all live output rows. |
| [`ColumnWord`](SymmetricPower/ColumnWord.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Searches the exact radix factor-word range for an ordered column word with the literal input histogram. |
| [`SymmetricPowerCode`](SymmetricPower/SymmetricPowerCode.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Runs the literal residue product for each ordered row assignment and sums the products selected by the original histogram. |
| [`SymmetricPowerReading`](SymmetricPower/SymmetricPowerReading.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Identifies the literal bounded ordered-row assignment range and the computed residue cell with the original linear-factor coefficient. |
| [`ColumnReading`](SymmetricPower/ColumnReading.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Proves the original homogeneous degree condition supplies a column search witness and identifies the decoded word's exact histogram. |
| [`SymmetricPowerFromExponents`](SymmetricPower/SymmetricPowerFromExponents.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Uses the computed input column word to read the original symmetric-power coefficient directly from the exponent histograms. |

## Monic quotients

| Module | Packet | Theorems |
|---|---|---|
| [`MonicTensor`](Monic/MonicTensor.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Compute each power-basis product by monic long division and pack the multiplication table. |
| [`MonicWordMultiplication`](Monic/MonicWordMultiplication.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Identify tensor digits with coefficients of reduced products of basis powers. |
| [`MonicUnitReading`](Monic/MonicUnitReading.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Show the bounded search accepts one as a unit. |
| [`MonicCommutative`](Monic/MonicCommutative.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Prove commutativity by exchanging the indices of a basis product. |
| [`MonicResidueReadback`](Monic/MonicResidueReadback.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Identify multiplication on decoded words with reduced polynomial multiplication and prove associativity. The proof uses the common prefix formula for monic products. |
| [`MonicResidueRepack`](Monic/MonicResidueRepack.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Extend associativity to arbitrary vector codes by repacking the live residues. |
| [`ResidueScalar`](Monic/ResidueScalar.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Pull scalars out of the left input of a residue product and out of either input of a monic product. |
| [`PowerBasis`](Monic/PowerBasis.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Compute products of monomials in any monic packet with matching dimensions and represent constants by the first basis vector. |
| [`UnitDigits`](Monic/UnitDigits.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Identify the digits of any certified unit of the monic quotient. |
| [`EvenVector`](Monic/EvenVector.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Select even coordinates, preserve addition and scalar multiplication and evaluate both parities of basis vectors. |
| [`DivisionReduction`](Monic/DivisionReduction.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Reduce a monic relation and carry agreement through the bounded long-division loop. |
| [`MonicWordAgreement`](Monic/MonicWordAgreement.lean) | Monic quotients | Repacking coefficients at a larger radix preserves them after reduction. Theorem `reduced_product_agreement` compares reduced products at a common working width when one coefficient modulus divides the other. |
| [`MonicLiftAgreement`](Monic/MonicLiftAgreement.lean) | Monic quotients | For positive target base q, `residue_relation_eq_lift` identifies the packed residue relation with the repacked coefficient word. Theorem `residue_relation_eq_prescribed` specializes to the selected word at modulus p^k. |
| [`PrescribedMonicReading`](Monic/PrescribedMonicReading.lean) | Monic quotients | In the standard model, `prescribed_monic_word_polynomial` reads the lifted polynomial over ℤ/(p^h). Given a root in a commutative algebra, `prescribed_monic_tensor_reads_powers` evaluates the multiplication table on powers of that root. |
| [`MonicTensorPrime`](Monic/MonicTensorPrime.lean) | Monic quotients | For 2 ≤ p ≤ q with p dividing q, `monic_power_word_prime_at` reduces each coefficient of a basis product modulo p. The iPRA theorem `monic_product_word_prime_at` reads the reduced tensor digit at its original address. |
| [`PacketEquality`](Monic/PacketEquality.lean) | Monic quotients | For a positive base, `project_eq_of_pack_eq` recovers equal projections from equal packed words. Theorem `eq_of_pack_eq` recovers equal normalized vectors, and `pack_bounded_word` repacks the digits of a bounded word. |
| [`PacketUnit`](Monic/PacketUnit.lean) | Monic quotients | In any packet of the prescribed dimensions, `certified_unit_basis` identifies a certified monic unit with the constant basis vector. Given this vector, `unit_square_of_basis` proves its idempotence. |
| [`MonicPresentation`](Monic/MonicPresentation.lean) | Monic quotients | A `MonicPresentation` specifies a packet with the required dimensions and constant vector. Theorem `mul_eq` compares multiplication across presentations without a word bound. Theorem `power_eq` compares powers when q ≥ 2, d ≥ 1 and R < q^d. |
| [`ProductReduction`](Monic/ProductReduction.lean) | [GRH iPRA translation](../../../../../docs/archived/grh_ipra_translation/) (C0–C2) | Reduce every coefficient of a packed product in a monic quotient at full width. |

## Residue vectors

| Module | Packet | Theorems |
|---|---|---|
| [`ResidueScalarIteration`](ResidueScalarIteration.lean) | Residue vectors | For a fixed right factor, `residue_iter_add` adds iteration lengths for any multiplication table. For `M ≥ 1` and `j ≤ i`, `residue_iter_scale_split` moves a scale at step `j` to the end of `i` steps. |
| [`SignedResidueSum`](SignedResidueSum.lean) | Residue vectors | For `M ≥ 1`, `signed_scalar_vector` gives the same vector for equal signed values. If every term acts on one fixed vector, `signed_residue_sum` replaces the vector sum by the action of the signed sum. |
| [`ResidueFilteredSum`](ResidueFilteredSum.lean) | Residue vectors | For `M ≥ 1`, `sum_hits` sums a fixed vector once per nonzero test result. With weight `a`, `sum_hits_weighted` scales the vector by `a` times the number of hits. |
| [`ResidueVectorFubini`](ResidueVectorFubini.lean) | Residue vectors | At positive modulus, `fold_add` separates the sum of pointwise vector additions. Theorem `vector_fubini` interchanges the row and column sums of any finite array, including either empty dimension. |
| [`ResidueActionFold`](ResidueActionFold.lean) | Residue vectors | Theorem `iterateScale_fold` moves a fixed scalar and repeated right multiplication through a finite sum, even with different layouts. |
| [`PrimitiveScalarReadback`](PrimitiveScalarReadback.lean) | Residue vectors | For a reduced rational, `integral_of_primitive_residue` proves integrality at p from a cleared residue comparison on a vector with a coordinate prime to p. With clearing factor p^t, `integral_of_primitive_power` needs only precision k > t. |

## Cyclic rational algebras

| Module | Packet | Theorems |
|---|---|---|
| [`CyclicConvolution`](CyclicConvolution.lean) | [`grh_ipra_proof`](../../../../../docs/reports/grh_ipra_proof/single_place_packets.md) (§"Rational arithmetic for the packets", item 5) | Proves `wellFormed_eq_of_represents` (without `canonical_equal`), `normalize_congr_cross`, `normalize_cancel_left`, `cyclic_product_comm`, single-sum coordinate reduction `cyclic_product_at_conv`, signed-denominator bridge `cyclic_product_represented`, division-free rational vector clearing (`vectorDenominator`, `scaledNumeratorZB`, `vector_entry_represents`, `scaledNumerator_eq_of_rationalEq`), and the cyclic conjugation involution `cyclicConjugate`. |
