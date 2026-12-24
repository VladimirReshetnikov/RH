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

## Rational vectors

| Module | Packet | Theorems |
|---|---|---|
| [`RationalBinomialVector`](RationalBinomialVector.lean) | Rational vectors | For any multiplication table of width d, `binomial_vector_at` reads a coordinate c < d of a binomial sum. Theorem `binomial_product_at` gives the scalar transform after fixed left multiplication for any output index c. |
| [`RationalBinomialVectorShift`](RationalBinomialVectorShift.lean) | Rational vectors | Theorem `binomial_vector_pascal` equates the packed degree m+1 transform with the packed degree m transform of the adjacent sums. Theorem `binomial_vector_eq_of_entries` allows comparison across degrees. |
| [`CyclicBinomialProjection`](CyclicBinomialProjection.lean) | Rational vectors | For any multiplication tensor, `rational_binomial_projection` commutes fixed left multiplication with a binomial transform as an equality of packed codes. Theorem `binomial_projection` specializes to cyclic multiplication. |
| [`RationalVectorAddition`](RationalVectorAddition.lean) | Rational vectors | Packed addition is commutative and associative. Theorem `rational_neg_add` gives the zero vector after adding the negative, while `rational_add_zero_at` shows that adding zero normalizes each input coordinate. |
| [`RationalVectorDistributivity`](RationalVectorDistributivity.lean) | Rational vectors | For any multiplication tensor, `rational_product_add_right`, `rational_product_scale_right` and `rational_product_zero_right` prove that left multiplication preserves sums, scalar multiples and zero as packed codes. |

## Cyclic rational algebras

| Module | Packet | Theorems |
|---|---|---|
| [`CyclicConvolution`](CyclicConvolution.lean) | [`grh_ipra_proof`](../../../../../docs/reports/grh_ipra_proof/single_place_packets.md) (§"Rational arithmetic for the packets", item 5) | Proves `wellFormed_eq_of_represents` (without `canonical_equal`), `normalize_congr_cross`, `normalize_cancel_left`, `cyclic_product_comm`, single-sum coordinate reduction `cyclic_product_at_conv`, signed-denominator bridge `cyclic_product_represented`, division-free rational vector clearing (`vectorDenominator`, `scaledNumeratorZB`, `vector_entry_represents`, `scaledNumerator_eq_of_rationalEq`), and the cyclic conjugation involution `cyclicConjugate`. |
| [`CyclicAssociativity`](CyclicAssociativity.lean) | Cyclic rational algebras | Theorem `cyclic_product_assoc` gives equality of both packed products even for unreduced inputs. For k,j < m, `cyclic_product_rotation` reads coordinate j after shifting the right factor and the output by k. |
| [`CyclicBinomialProduct`](CyclicBinomialProduct.lean) | Cyclic rational algebras | For c < d, `product_comm` proves symmetry of the degree m binomial sum of the c-th coordinates of Fᵢ Gₘ₋ᵢ in the cyclic algebra of dimension d. |
| [`CyclicBinomialExchange`](CyclicBinomialExchange.lean) | Cyclic rational algebras | For a coordinate c < d, `product_translate` gives Pₘ(F,TG) = Pₘ(G,TF), where P is the cyclic binomial product and T the vector binomial transform. |
| [`CyclicBinomialSeed`](CyclicBinomialSeed.lean) | Cyclic rational algebras | If Fᵢ is the rotated binomial transform for 1 ≤ i ≤ m with an additive correction E at zero, `product_seed` isolates GₘE in the binomial product of G and F. This includes m = 0. |
| [`CyclicBinomialAdjacent`](CyclicBinomialAdjacent.lean) | Cyclic rational algebras | For Yᵢ = Fᵢ₊₁ + Fᵢ, `adjacent_transform` identifies Tᵢ(Y) with Tᵢ₊₁(F). Given the rotated transform law through m+1, `product_adjacent` decomposes Pₘ(G,Y) into Pₘ(G,F) and the rotated Pₘ(G,TY). |
| [`CyclicBinomialRecurrence`](CyclicBinomialRecurrence.lean) | Cyclic rational algebras | Theorem `quadratic` gives Pₘ(F,F) = Fₘ₊₁ + Fₘ at coordinate c < d under the rotated shift law through m+1 with initial correction E, provided multiplication by E fixes that coordinate of Fₘ and Fₘ₊₁. |
| [`CyclicReduction`](CyclicReduction.lean) | Cyclic rational algebras | Cyclic multiplication by the basis vector at zero normalizes the entries. Theorem `reduce_twice` proves idempotence, and `reduce_add` and `reduce_product` fix packed sums and products. |
| [`CyclicQuotient`](CyclicQuotient.lean) | Cyclic rational algebras | For an iPRA context Γ and dimension term d, `of_eq` identifies quotient equality with derivability in Γ of equality after reduction. Theorem `of_exact` removes the reductions on fixed representatives. |
| [`CyclicRing`](CyclicRing.lean) | Cyclic rational algebras | The quotient carries a Lean CommRing instance at any dimension term. Theorem `product_eq` turns equality of two quotient products into an iPRA derivation of equality of the packed cyclic products. |
| [`CyclicNaturalScale`](CyclicNaturalScale.lean) | Cyclic rational algebras | For natural terms a and b, `scale_nat_add` splits scaling by a+b. For fixed numerals, `of_nat_scale` identifies scaling with multiplication by the natural cast in the quotient ring. |
| [`CyclicBinomialZero`](CyclicBinomialZero.lean) | Cyclic rational algebras | At degree zero, `binomial_zero` gives the reduced initial vector. In the quotient, `of_phase_binomial_zero` reads its rotation by k as multiplication by the basis vector at k. |
| [`CyclicBinomialNumeral`](CyclicBinomialNumeral.lean) | Cyclic rational algebras | For fixed natural lengths and degrees, `of_vector_sum` reads the encoded sum as a finite ring sum, and `of_binomial` reads the transform with the usual binomial weights. |
| [`CyclicBinomialExpansion`](CyclicBinomialExpansion.lean) | Cyclic rational algebras | Theorem `convolution_at` recovers the binomial product at each coordinate. At any fixed degree, `of_convolution` expands it in the ring with independent parameters for the two input families. |
| [`CyclicDilation`](CyclicDilation.lean) | Cyclic rational algebras | For d ≥ 2 and gcd(u,d) = 1, `dilate_product` preserves the cyclic product under the permutation that reads coordinate ui mod d at i. Theorem `dilate_comp` composes dilations for d ≥ 1. |
| [`CyclicScaleReduction`](CyclicScaleReduction.lean) | Cyclic rational algebras | Theorem `reduce_scale` shows that scaling any packed vector by any rational code already gives a reduced vector. |
| [`CyclicConjugation`](CyclicConjugation.lean) | Cyclic rational algebras | Theorem `cyclic_conjugate_dilate` identifies conjugation with negating the index and reducing. Applying it twice reduces the input. Theorem `cyclic_mul_conjugate_basis` inverts each in-range basis vector. |
| [`CyclicRingDilation`](CyclicRingDilation.lean) | Cyclic rational algebras | Theorems `dilate_add` and `dilate_reduce` hold for any multiplier. For d ≥ 2, each unit modulo d induces a ring endomorphism by `of_dilate`. |
| [`CyclicRingConjugation`](CyclicRingConjugation.lean) | Cyclic rational algebras | For d ≥ 2, `adjoint_involutive` and `adjoint_dilation` give an involution commuting with all unit dilations. Theorem `basis_mul_adjoint` identifies the adjoint of a basis element with its inverse. |
| [`CyclicCorrelation`](CyclicCorrelation.lean) | Cyclic rational algebras | For N ≥ 1, `cyclic_product_zero_of_entries` reads a dot product as the constant coefficient of W*Y. For N ≥ 2, `correlation_eq_product` takes Y to be any dilation of V. |
| [`CyclicRingPowers`](CyclicRingPowers.lean) | Cyclic rational algebras | Starting at the reduced identity, `reduce_power` gives canonical powers and `power_add` splits a sum of arbitrary iPRA exponents into an exact product of packed powers. |
| [`CyclicCauchy`](CyclicCauchy.lean) | Cyclic rational algebras | For N ≥ 1, `cyclic_cauchy` gives nonnegative diagonal coefficients and C² ≤ AB, where A, B and C are the constant coefficients of `X* X`, `Y* Y` and `X* Y` respectively. |
| [`CyclicPowerAdjoint`](CyclicPowerAdjoint.lean) | Cyclic rational algebras | Theorem `power_congr` allows any representative of a cyclic class as base. Powers distribute over products and commute with unit dilations. For skew X, `adjoint_power_of_skew` gives `(Xᵏ)* = (−1)ᵏ Xᵏ` at period d ≥ 2. |
| [`CyclicPowerUnit`](CyclicPowerUnit.lean) | Cyclic rational algebras | Every internal power of an element X with X² = 1 squares to the identity. For i ≤ h, `power_difference` gives Xʰ Xⁱ = Xʰ⁻ⁱ in the cyclic ring. |
| [`CyclicProductCap`](CyclicProductCap.lean) | Cyclic rational algebras | Starting with code bound A, `cap_le_succ` preserves each earlier bound and `times_le_succ` covers one more cyclic product with a right factor of code at most F. |
| [`CyclicDualDilation`](CyclicDualDilation.lean) | Cyclic rational algebras | For a unit u modulo d ≥ 2, `cyclic_dual_dilation` moves a dilation of the second factor to the first factor with inverse multiplier at coefficient zero. Neither factor needs normalization. |
| [`CyclicUnitOrbit`](CyclicUnitOrbit.lean) | Cyclic rational algebras | Theorem `product_sum` reads each entry of A times the sum of unit dilations of Y. For N ≥ 2 the sum is invariant under units and `orbit_zero` gives φ(N)Y[0] at zero. |
| [`CyclicWeightedDilation`](CyclicWeightedDilation.lean) | Cyclic rational algebras | Theorem `probe_coord` pairs a weighted sum of inverse dilations with X. For d ≥ 2, `body_unit` moves each unit dilation to X. For a zero weight, `body_zero` needs only d ≥ 1. |
| [`CyclicRepresentatives`](CyclicRepresentatives.lean) | Cyclic rational algebras | At an index below the dimension, `entry_add` preserves a positive common denominator. Theorems `entry_neg` and `entry_nat_scale` preserve any denominator. General rational scaling multiplies the two denominators. |
| [`CyclicRingCoordinates`](CyclicRingCoordinates.lean) | Cyclic rational algebras | Theorem `coord_eq` turns equality of products in the quotient ring into equality of their rational codes at each in-range coordinate. Theorems `coord_move` and `coord_swap` rearrange three factors. |
| [`CyclicSkewMoments`](CyclicSkewMoments.lean) | Cyclic rational algebras | At period d ≥ 2 set `Xₖ = R Jᵏ` and `Hₖ = Xₖ* Xₖ`. If `J* = −J` then `skewMoment_cross` gives `Xₖ* Xₖ₊₂ = −Hₖ₊₁`. Theorem `skewMoment_log_convex` yields log-convexity at coordinate zero. |
| [`CyclicPositiveSquares`](CyclicPositiveSquares.lean) | Cyclic rational algebras | Products and unit dilations preserve adjoint squares X*X in the cyclic ring. Their constant coefficients are nonnegative for every representative. Two skew elements give squares from their sum and difference. |
| [`CyclicSquareBounds`](CyclicSquareBounds.lean) | Cyclic rational algebras | For cyclic vectors M,L at period d ≥ 2, `bounds_of_squares` proves −M[0] ≤ L[0] ≤ M[0] whenever M+L and M−L are adjoint squares. |
| [`CyclicDilationEndpoints`](CyclicDilationEndpoints.lean) | Cyclic rational algebras | For N ≥ 2 dilation by 1 gives the identity and dilation by −1 gives the adjoint in the cyclic ring. After multiplication the corresponding equalities hold for packed vectors, with a sign change for skew inputs. |
| [`CyclicSignedCoordinate`](CyclicSignedCoordinate.lean) | Cyclic rational algebras | A zero product coordinate stays zero under scalar multiplication of the first factor and under multiplication by any internal power of a scalar multiple of the unit. |
| [`CyclicWeightedTest`](CyclicWeightedTest.lean) | Cyclic rational algebras | With two designated indices in range, a² positive and total majorant below 4A, `positive_probe` sums the pointwise lower bounds to obtain a positive constant coefficient of the scaled pairing. |
| [`DigitAssemblyAndCarryCancellation`](DigitAssemblyAndCarryCancellation.lean) | High-digit assembly and cancellation (general outside `GRH`) | Radix output decoding and three-share lifted carries (`radixOutput`, `threeShareCarry`, `threeShare_exact_lift`, `threeShareCarry_bound`), aperture support height and profile, triangular carry-perturbed digit reads, sharing-term cancellation, three-block precision schedule, and `two_bounds_rh_contradiction`. |
| [`PadSplitClockAndKeepElimination`](PadSplitClockAndKeepElimination.lean) | High-digit angular clock and Keep elimination (general outside `GRH`) | Pad-split dual reduction (`padLowSignal` recoveries), dyadic band inclusions, Keep/Correction counts, program-comparison discrepancy bounds, angular-clock displacement and step-speed sandwich, Keep side-piece exclusions, and `tagStep` cap saturation. |
| [`CellQuotientAndPadDisplacement`](CellQuotientAndPadDisplacement.lean) | Cell quotient directness, pad displacement, and short-interval primes (general outside `GRH`) | Profile `join`/`meet` algebra and local cell directness, pad profile dominance and displacement vanishing (`a:padslow`), free correction on `s_+` (`a:upgrade`), and `short_interval_prime_count_lower` (`cor:short`). |
| [`AngularDisplacementFactorization`](AngularDisplacementFactorization.lean) | Ordered factorization by angular displacement (general outside `GRH`) | Signed path displacement telescoping, slope interval closure, squarefree polarized monomials & nilpotent truncation, Atkinson three-interval splitting (`a:factor`), single-slot side absorption (`a:cancel`), and fast-window pigeonhole slot allocation. |
