# Finite fields in iPRA

Back to the [proof guide](README.md).

## Words

| Module | Result |
|---|---|
| [`Product`](Words/Product.lean) | `WordField.cancel` and `closed` use the monic inverse search to multiply nonzero residues at a common working width. |
| [`ProperFactor`](Words/ProperFactor.lean) | `WordField.no_proper_product` excludes a bounded monic factorization of a field modulus. |
| [`Additive`](Words/Additive.lean) | `WordField.minus_mem` distinguishes different reduced words. `distribute` proves the distributive law at the common width. |
| [`PacketArithmetic`](Words/PacketArithmetic.lean) | Theorem `pack_sum_vector` sends coordinate addition to word addition. For p ≥ 2 and R < p^d, `monic_product_code_eq_mul` identifies the packed monic product with word multiplication despite the different working widths. |
| [`Power`](Words/Power.lean) | `WordField.power_mem` and `power_add` iterate the reduced polynomial product at arbitrary exponents. |
| [`SumLaws`](Words/SumLaws.lean) | `cancel_plus` and `plus_one` give additive cancellation and the constant increment at the field width. |
| [`Period`](Words/Period.lean) | `WordField.cycle` and `minimal` compute the first positive return of every nonzero element. |
| [`PowerReduction`](Words/PowerReduction.lean) | `WordField.reduce` and `divisible` reduce exponents modulo the computed order. `distinct` separates the powers in a single period. |
| [`Coset`](Words/Coset.lean) | `WordField.arrive` finds a distance to the least residue of a multiplicative coset. `least_le` verifies minimality at every exponent. |
| [`Translation`](Words/Translation.lean) | `WordField.same_coset` and `step_distance` derive invariance of the representative and the one-step law for powers of the translating element. |
| [`UnitIndices`](Words/UnitIndices.lean) | `WordField.read_action` and `act_act` index multiplication and its inverse on the nonzero words. |
| [`RootDegree`](Words/RootDegree.lean) | Choose field degrees with group size divisible by the desired order using the multiplicative order or Euler's theorem. |
| [`UnitPermutation`](Words/UnitPermutation.lean) | `WordField.sum_eq` preserves the distance sum under this permutation. |
| [`PaddedDegree`](Words/PaddedDegree.lean) | Multiply the multiplicative order by a requested width. The result meets the width bound and retains divisibility of the group size. |
| [`EvenExtension`](Words/EvenExtension.lean) | For prime `p`, `H ≥ 1`, `p ∤ H` and `L = 2^j ∣ H`, `tested_even_extension` gives an even `c ≥ 2` with `H ∣ p^c − 1`. It uses `2 ord_H(p)` if `L ∣ p+1` and `ord_H(−p)` otherwise. |
| [`Fermat`](Words/Fermat.lean) | `WordField.fermat` proves the return at p^d − 1 and `fixed` gives the p^d power of every word, including zero. |
| [`Frobenius`](Words/Frobenius.lean) | `WordField.frobenius` computes the exponent of each conjugate. `read_exponent` recovers the rotation given a generator. |
| [`ConjugateProduct`](Words/ConjugateProduct.lean) | `WordField.vanishes` and `nonzero` compute the conjugate product at its initial root and away from the orbit. |
| [`Geom`](Words/Geom.lean) | `geom_head` removes the first term of a geometric sum, and `geom_one` reads the sum at one modulo p. |
| [`Horner`](Words/Horner.lean) | `WordField.evaluate` reads a monic polynomial by Horner evaluation at the selected field power. |
| [`Maximum`](Words/Maximum.lean) | `WordField.maximum` selects a nonzero residue of largest multiplicative order by bounded search. |
| [`Orders`](Words/Orders.lean) | `order_factor` computes the order of a power by a divisor and `power_product` distributes powers over residue multiplication. |
| [`ConjugateShift`](Words/ConjugateShift.lean) | `conjugate_power` moves the p-power map through the list of conjugates. |
| [`CoprimeOrder`](Words/CoprimeOrder.lean) | `product_order_dvd` combines coprime orders into a divisor of the product element's order. |
| [`Rotation`](Words/Rotation.lean) | `rotate` shows that starting at the next conjugate leaves the product over a complete orbit unchanged. |
| [`Parts`](Words/Parts.lean) | `part_bound` controls each prime-power part of any order by that in the selected order. |
| [`Exponent`](Words/Exponent.lean) | `common_return` shows that the maximal order is a return exponent for every nonzero word. |
| [`Orthogonality`](Words/Orthogonality.lean) | `geom_fixed` kills all nonconstant powers below the common exponent, while `characteristic` shows the exponent survives modulo p. |
| [`Generator`](Words/Generator.lean) | `WordField.cyclic` constructs a generator of order p^d − 1 for every accepted irreducible field presentation. |
| [`Constants`](Words/Constants.lean) | `scalar_fixed` transfers the p-power identity on constants from the degree-one presentation. |
| [`OrderRoot`](Words/OrderRoot.lean) | Raise the maximal word to the cofactor of a divisor of the group size and prove exact order. All smaller positive powers differ from one. |
| [`RootIndex`](Words/RootIndex.lean) | `root_index_injective` packs k-th roots of unity into k slots by exact division of the scaled distance. |
| [`FixedList`](Words/FixedList.lean) | `list_bound` indexes the nonzero constants and one additional candidate by slots below p−1. |
| [`PrimeField`](Words/PrimeField.lean) | `fixed_iff_constant` proves in iPRA that the fixed words of the p-power map are precisely the words below p. |
| [`Pascal`](Words/Pascal.lean) | `choose_step` transfers Pascal's identity to field coefficients and `choose_prime` annihilates the interior of row p. |
| [`BinomialRow`](Words/BinomialRow.lean) | `term_step` gives the two contributions to each interior term of the binomial expansion at a field word. |
| [`BinomialStep`](Words/BinomialStep.lean) | `row_next` sums the Pascal recurrence, including the two boundary terms. |
| [`Binomial`](Words/Binomial.lean) | `shift_power` derives (1+x)^p = 1+x^p by evaluating the binomial expansion at row p. |
| [`FrobeniusAdd`](Words/FrobeniusAdd.lean) | `frobenius_add` proves that the p-power map preserves addition for arbitrary field words. |
| [`FrobeniusProduct`](Words/FrobeniusProduct.lean) | `frobenius_product` proves F(x)^p = F(x^p) for the complete product of linear factors. |
| [`SignedFrobenius`](Words/SignedFrobenius.lean) | For z of order D and b + b^p = 0, `frobenius_pair_even` and `frobenius_pair_odd` compute the k-th Frobenius iterate of (z^u,b). Its exponent is u p^k modulo D and its second coordinate alternates between b and b^p. |
| [`SignedEvaluation`](Words/SignedEvaluation.lean) | Theorems `signed_zero_even` and `signed_zero_odd` transport vanishing of A(z^u) + b C(z^u) to the two parities of the Frobenius orbit, for any coefficient width. |
| [`SignedSeparation`](Words/SignedSeparation.lean) | Given two distinct field elements b and t, `signed_zero_parts` deduces A(y) = C(y) = 0 from vanishing of A(y) + b C(y) and A(y) + t C(y) by cancellation. |
| [`InertPairEvaluation`](Words/InertPairEvaluation.lean) | If b² = −δ and X² + δ has no root in the prime field, `inert_distinct` gives b ≠ b^p. Then `inert_zero_parts` separates the two evaluations at b and b^p. |
| [`UnitPowerVector`](Words/UnitPowerVector.lean) | For z of order D, `entry_point` reads the power of z at each reduced residue label. Theorem `entry_distinct` separates the entries by their exponents below D. |
| [`UnitPowerInputs`](Words/UnitPowerInputs.lean) | The predicate `signedOrbit` records the field, order, coprimality and two distinct conjugates. Under the dyadic and inert hypotheses, `opposite_orbit` supplies these inputs and the separate dimension identity in degree ord_D(−p). |
| [`UnitPowerTest`](Words/UnitPowerTest.lean) | From one zero signed value per p² cycle, `two_values` gives both conjugate evaluations at each reduced residue power. Then `two_scans` gives vanishing of the two polynomial scans separately. |
| [`UnitPowerSeparation`](Words/UnitPowerSeparation.lean) | For words A,C below p^φ(D), `zero_of_test` gives A = C = 0 from the signed orbit test at width φ(D). The proof applies the finite field root bound twice to the same list of distinct powers. |
| [`ScanPrefix`](Words/ScanPrefix.lean) | Theorem `scan_prepend_of_bounds` tracks a new leading coefficient in a monic quotient. The weighted digit recurrence also specializes to fields. |
| [`ScanMatrix`](Words/ScanMatrix.lean) | Column j stores the digits of b x^j. Theorem `scan_matrix_action_of_bounds` reads the weighted evaluation in a monic quotient, and `scan_matrix_action` specializes it to a field. |
| [`SignedMatrix`](Words/SignedMatrix.lean) | For bounded point and weight in a monic quotient, `signed_matrix_action_of_bounds` reads A(x) + b C(x) on a stacked input. Theorem `signed_matrix_column_of_bounds` splits a bounded column into its two halves. |
| [`UnitPowerMatrix`](Words/UnitPowerMatrix.lean) | The construction `matrixOver` fixes the p² orbit leaders while varying the coefficient modulus q. At q = p, `test_of_kernel` turns a column killed by the stacked signed evaluation matrix into the polynomial test on its two halves. |
| [`UnitPowerBasis`](Words/UnitPowerBasis.lean) | Theorem `column_kernel` gives a trivial right kernel for the residue matrix. With the dimension identity, `matrix_basis` gives its inverse and `lifted_basis` inverts any bounded square lift reducing to that matrix, with matching inverse modulo p. |
| [`MonicPowerAgreement`](Words/MonicPowerAgreement.lean) | For moduli p,q ≥ 2 with p dividing q and positive degree, `monic_power_agreement` preserves digitwise agreement of bounded words under powers when the relation words also fit and agree. |
| [`MonicScanMatrix`](Words/MonicScanMatrix.lean) | Theorem `scan_matrix_project` reduces a weighted evaluation matrix entry by entry when the bounded relation, argument and weight agree modulo the smaller modulus. |
| [`MonicSignedMatrix`](Words/MonicSignedMatrix.lean) | Theorem `signed_matrix_project` compares both halves of a signed block. For q = p^k with k ≥ 1, `signed_matrix_power_project` specializes to an argument Z^u in the lifted monic relation and gives the block at z^u modulo p. |
| [`UnitPowerProjection`](Words/UnitPowerProjection.lean) | For bounded lifts of the two field words with matching residues, `project_matrix` reduces all signed blocks in the same leader order. Given the dimension identity, `monic_basis` also gives the inverse and its reduction. |
| [`MonicWordLaws`](Words/MonicWordLaws.lean) | In a monic quotient at modulus q ≥ 2, `monic_mul_lt` and `monic_power_lt` bound the result words. The module gives associativity, distributivity and the scalar digit calculation `monic_scalar_digit`. |
| [`UnitPowerReading`](Words/UnitPowerReading.lean) | Theorem `matrixOver_action_at` reads a signed output block at any coefficient modulus q ≥ 2. For a bounded column, `matrixOver_column_at` gives the two polynomial evaluations combined with their weight, and `matrixOver_digit_at` reads digit j d + i directly. |
| [`Separation`](Words/Separation.lean) | Compute the inverse D of one minus a field word A distinct from one, and prove D = 1 + A D for the geometric sum. |
| [`ScalarAction`](Words/ScalarAction.lean) | Read a sum and a product with a scalar digit by digit. |
| [`CompanionImageCount`](Words/CompanionImageCount.lean) | In a valid field presentation of size `q = p^d`, `companion_image_count` gives `[b choose k]_q` distinct images from `k` companion copies when there are `q^b` intertwiners from one copy. |
| [`CompanionKernelDimension`](Words/CompanionKernelDimension.lean) | For `q = p^f` and `WY = YU` with full companion count for `U`, `kernel_count` gives `q^b` vectors in the kernel. Then `kernel_dimension` gives prime nullity `f b`. |
| [`CompanionKernelImages`](Words/CompanionKernelImages.lean) | For `WY = YU` with `f h` excess rows and full companion counts for `U` and `Wᵀ`, `kernel_image_pair` counts distinct images of frames from `j` companion blocks in the two kernels as `[b choose j]_q` and `[b+h choose j]_q`. |
| [`CompanionKernelPair`](Words/CompanionKernelPair.lean) | For a rectangle intertwining sums of transposed companion blocks, `standard_kernel_image_pair` supplies both Gaussian image counts. The transpose uses the original companion blocks. |
| [`FieldRectangle`](Words/FieldRectangle.lean) | For a valid field presentation, `fieldRectangle_block` expands each entry as the transpose of its multiplication matrix. For `n+h` rows and `n` columns, `fieldRectangle_images` counts frame images in both kernels in prime coordinates. For a positive degree over a composite modulus as well, `fieldRectangle_scalars` shows that the expansion intertwines every scalar action. |
| [`MatrixAction`](Words/MatrixAction.lean) | Over any coefficient modulus at least two, `action_entry_of_bounds` reads the row action as polynomial multiplication and `matrix_product_of_bounds` identifies the matrix of a product. |
| [`FieldImageCounts`](Words/FieldImageCounts.lean) | For a field rectangle with `n+h` rows, `n` columns and extension nullity `d`, `source_count` and `target_count` give the weighted Gaussian coefficients `z^((n+h)i) [d choose i]_q` and `z^(nj) [d+h choose j]_q`. |
| [`FieldImageTransfer`](Words/FieldImageTransfer.lean) | For `q = p^f = z²`, `z = p^b`, `h = T+1` and `μ ≥ b(Ti+i²)`, `image_transfer` evaluates the signed sum of weighted target counts as `p^μ` times the weighted source count. For `i ≤ r ≤ T` and `2b ≤ B`, `image_transfer_box` takes `μ = B r T`. |
| [`FieldImageAction`](Words/FieldImageAction.lean) | For `M ≥ 1` and a row satisfying `appliesImageAction`, `image_action_contract` combines the `j` and `i−j` right multiplications in each term. The resulting vector is the common iterate scaled by the signed integer row sum. |
| [`PackedImageAction`](Words/PackedImageAction.lean) | For `q = p^f = z²`, `z = p^b`, `h = T+1`, `μ ≥ b(Ti+i²)` and `M ≥ 1`, `image_action` evaluates the packed row as the common iterate scaled by the weighted source count and `p^μ`. For `i ≤ r ≤ T` and `2b ≤ B`, `image_action_box` uses `μ = B r T`. |
| [`FieldHankel`](Words/FieldHankel.lean) | For a valid field presentation, `fieldHankel_basis` and `fieldHankel_symmetric` give an invertible symmetric matrix `K`, including in degree one. For every field element, `fieldHankel_scalar` gives `K M(x)ᵀ = M(x) K`. |
| [`FieldRectangleTranspose`](Words/FieldRectangleTranspose.lean) | Let `Y` and `Z` expand a field matrix `A` of shape `r × s` and its field transpose. For diagonal copies of the pairing, `fieldRectangle_transpose` gives `Yᵀ K_r = K_s Z`, and `fieldRectangle_transpose_kernel` gives `Yᵀ(K_r X) = 0 ↔ ZX = 0`. |
| [`OppositeOrderAction`](Words/OppositeOrderAction.lean) | For prime `p` and even order `f` of `−p` modulo `D`, `opposite_root` constructs a root of order `D` in the first field presentation of degree `f`. Under the dyadic condition, `image_action_dyadic` specializes the triangular row through `i ≤ r < h` at every precision `p^K`. |
| [`FieldTransposeIncidence`](Words/FieldTransposeIncidence.lean) | For any field matrix and dimension, `fieldRectangle_transpose_count` equates the number of invariant images killed by the expansion of the field transpose with the count for the transpose of the expansion. |
| [`FieldIncidenceSum`](Words/FieldIncidenceSum.lean) | For an intertwiner `Y`, `incidence_sum` sums a weighted vector over ambient images with `YX = 0`. Theorems `source_incidence` and `target_incidence` give the two weighted counts by expanding a field matrix and its field transpose separately. |
| [`FieldIncidenceAction`](Words/FieldIncidenceAction.lean) | At any positive modulus, `incidence_action` expresses the cleared source incidence sum as an integral triangular combination of target incidence sums. The same input vector and right factor are used throughout the row. |
| [`FieldResponseGrid`](Words/FieldResponseGrid.lean) | The matrix index determines the input to a vector program. Theorem `responseGrid_at` reads one term at a matrix and degree. |
| [`FieldResponseRows`](Words/FieldResponseRows.lean) | Theorem `response_rows` evaluates the sum in matrix order. Theorem `response_column` collects the common coefficient at fixed degree. |
| [`FieldResponseTransfer`](Words/FieldResponseTransfer.lean) | For a response vector depending on the input matrix, `response_transfer` evaluates the triangular row acting on the sums over all field rectangles. |
| [`CompanionFrameCompletion`](Words/CompanionFrameCompletion.lean) | For a valid field presentation, `companion_frame_grow` extends a frame up to the dimension of the intertwiner space. Theorem `dual_representative_completion` completes each selected image representative for the transposed companion blocks to a basis. |
| [`FieldRectangleRecovery`](Words/FieldRectangleRecovery.lean) | Read each field entry from the first column of its multiplication block by `fieldRectangle_read`. For a bounded input, `zero_of_fieldRectangle` reflects vanishing of the expansion. |
| [`FieldCosetTest`](Words/FieldCosetTest.lean) | The completed basis gives the image incidence bit at depth zero and zero at positive minimal depth. Theorems `field_coset_test` and `field_transpose_coset_test` cover the input and its field transpose. |
| [`FieldCosetPowers`](Words/FieldCosetPowers.lean) | For compatible lifts in prime coordinates, `field_coset_powers` reduces the two divisibility tests to the leading test. Theorems `field_power_test` and `field_transpose_power_test` use an explicit lift of the completed basis. |
| [`FieldRectangleDecode`](Words/FieldRectangleDecode.lean) | Theorems `fieldDecode_rectangle` and `fieldRectangle_decode` give inverse maps between bounded field matrices and bounded prime-coordinate rectangles intertwining the dual companion actions. |
| [`FieldCosetAdjustment`](Words/FieldCosetAdjustment.lean) | The adjusted basis LK and its inverse commute with the dual action. Theorem `adjusted_prefix` gives the first k blocks as X Kₖ, and `adjusted_leading` preserves the test for every input and depth. |
| [`FieldCosetDecode`](Words/FieldCosetDecode.lean) | The decoded basis and inverse expand to inverse matrices by `coset_words_basis`. Theorem `coset_word_powers` reduces both power tests for any compatible coordinate lift of this basis to incidence at depth zero. |
| [`FieldCosetLift`](Words/FieldCosetLift.lean) | Each coordinate lift of the decoded basis has a computed inverse reducing to the decoded inverse by `coset_lift_basis`. Theorem `coset_lift_intertwines` carries a commuting action to that inverse. |
| [`MonicMatrixLift`](Words/MonicMatrixLift.lean) | Lift each coefficient of the relation and of every matrix entry. Then `liftRectangle_project` recovers the original coordinate rectangle modulo the smaller base. |
| [`MonicBlockDecode`](Words/MonicBlockDecode.lean) | For any bounded monic relation of positive degree, `monic_rectangle_decode` recovers a bounded rectangle intertwining the dual companion actions by reading one column per block. |
| [`MonicCosetLift`](Words/MonicCosetLift.lean) | At every positive precision the lifted coset basis and its inverse commute with each scalar by `monic_coset_scalars`. Theorem `monic_coset_inverse_word` decodes the inverse, and `monic_coset_powers` gives the incidence test at minimal depth. |

## Orbits

| Module | Result |
|---|---|
| [`OrbitIndices`](Orbits/OrbitIndices.lean) | `recover` proves uniqueness of a word from its least representative and its bounded distance. |
| [`OrbitGenerator`](Orbits/OrbitGenerator.lean) | `OrbitRead.unit_power` keeps full multiplicative order at every unit exponent. |
| [`OrbitSum`](Orbits/OrbitSum.lean) | `rectangle` sums the powers of a multiplicative orbit by rows and `walk_power` interchanges the two exponents. |
| [`OrbitColumn`](Orbits/OrbitColumn.lean) | `add_column` computes the contribution of an extra column by a single geometric sum. |
| [`OrbitColumns`](Orbits/OrbitColumns.lean) | `orbit_sum` evaluates the square of powers by its constant column, giving the maximal order modulo p. |
| [`OrbitRows`](Orbits/OrbitRows.lean) | `vanishing_rows` shows that the rectangular sum vanishes if the orbit of a nonzero word misses one. |
| [`OrbitRead`](Orbits/OrbitRead.lean) | `OrbitRead.scan` evaluates any prefix of a word at a field element with the input length independent of the field degree. |
| [`OrbitPadding`](Orbits/OrbitPadding.lean) | `OrbitRead.monic` agrees with the root test after adjoining the leading one. Leading zeros preserve readings. |
| [`OrbitLinear`](Orbits/OrbitLinear.lean) | `OrbitRead.add` and `scale` prove linearity over the constants. |
| [`OrbitShift`](Orbits/OrbitShift.lean) | `OrbitRead.shift` reads multiplication by X as multiplication by the evaluation point. |
| [`OrbitReduction`](Orbits/OrbitReduction.lean) | `OrbitRead.reduce` preserves evaluation through one monic division at a root. |
| [`OrbitPowers`](Orbits/OrbitPowers.lean) | `OrbitRead.powers` maps powers of the class of X in the monic quotient to the corresponding powers of the given root. |
| [`OrbitRegular`](Orbits/OrbitRegular.lean) | `OrbitRead.distinct` and `regular` separate the powers of X modulo a word vanishing at a generator. |
| [`OrbitAppend`](Orbits/OrbitAppend.lean) | `OrbitRead.bounded` indexes the extended list of powers and one requested nonzero word by predecessors. |
| [`OrbitCover`](Orbits/OrbitCover.lean) | `OrbitRead.covers` produces a power index for each nonzero word without assuming the defining monic is irreducible. |
| [`OrbitField`](Orbits/OrbitField.lean) | `OrbitRead.field` uses the complete power list to prove the irreducibility bit for a monic relation at a generator. |
| [`OrbitPrimitive`](Orbits/OrbitPrimitive.lean) | `OrbitRead.of_unit_root` proves the word is irreducible and its class of X generates the nonzero elements. |
| [`OrbitFaithful`](Orbits/OrbitFaithful.lean) | `OrbitRead.faithful` proves equality of lower words from equal evaluations at a generating root. |
| [`OrbitUnique`](Orbits/OrbitUnique.lean) | `OrbitRead.canonical` identifies every monic relation of the field degree at a generator with the encoded conjugate product. |
| [`OrbitConjugate`](Orbits/OrbitConjugate.lean) | `OrbitRead.rotated` transports the Horner root equation along any power of Frobenius. |

## Monic

| Module | Result |
|---|---|
| [`MonicCode`](Monic/MonicCode.lean) | `Monic.ext` equates packed monic polynomials from their lower coefficients in the extension field. |
| [`MonicFactor`](Monic/MonicFactor.lean) | `Monic.adjoin_at` computes each coefficient of multiplication by X+a and bounds the new word. |
| [`MonicOrbit`](Monic/MonicOrbit.lean) | `Monic.orbit_small` bounds the word of coefficients of the product through any number of conjugates. |
| [`MonicPadding`](Monic/MonicPadding.lean) | `Monic.adjoin_all` computes every lower digit after adjoining a linear factor, including the zero tail. |
| [`MonicValue`](Monic/MonicValue.lean) | `Monic.append` evaluates the next coefficient of the descending field word. |
| [`MonicCommute`](Monic/MonicCommute.lean) | `Monic.commute` allows consecutive linear factors to be interchanged in the coefficient code. |
| [`MonicTwist`](Monic/MonicTwist.lean) | `Monic.twist_all` applies Frobenius to the entire padded list. |
| [`MonicPrefix`](Monic/MonicPrefix.lean) | `Monic.prefix_adjoin` compares every prefix with the corresponding two prefixes before multiplying by a linear factor. |
| [`MonicRotation`](Monic/MonicRotation.lean) | `Monic.orbit_rotate` proves invariance of the coefficient word when the starting point is raised to the p-th power. |
| [`MonicTwistFactor`](Monic/MonicTwistFactor.lean) | `Monic.twist_adjoin` commutes Frobenius with adjoining a linear factor. |
| [`MonicEvaluate`](Monic/MonicEvaluate.lean) | `Monic.value_orbit` identifies the evaluated word with the conjugate product. |
| [`MonicFixed`](Monic/MonicFixed.lean) | `Monic.fixed_coeff` bounds each coefficient of the full conjugate product by p. |
| [`MonicDescent`](Monic/MonicDescent.lean) | `Monic.read_encode` identifies the prime-field digit at the index used by Horner evaluation. |
| [`MonicCompare`](Monic/MonicCompare.lean) | `Monic.evaluate_product` evaluates the encoded prime-field polynomial at any field element. |

## Annihilators

| Module | Result |
|---|---|
| [`AnnihilatorAction`](Annihilators/AnnihilatorAction.lean) | `act_product` composes polynomial actions before any irreducibility assumption. |
| [`AnnihilatorRotation`](Annihilators/AnnihilatorRotation.lean) | `period_of_power` transfers a period to every power in a monic quotient. |
| [`AnnihilatorSearch`](Annihilators/AnnihilatorSearch.lean) | `minimal_word` bounds the first nonzero polynomial killing a nonzero element of a principal ideal. |
| [`AnnihilatorWitness`](Annihilators/AnnihilatorWitness.lean) | `chosen` computes both the annihilator and a multiplier giving a nonzero residue it kills. |
| [`AnnihilatorNormalize`](Annihilators/AnnihilatorNormalize.lean) | `normalized` scales the polynomial to a monic annihilator while preserving the selected nonzero residue. |
| [`AnnihilatorLeast`](Annihilators/AnnihilatorLeast.lean) | `least_spec` gives positive degree and `short_zero` excludes lower-degree nonzero annihilators throughout the ideal. |
| [`AnnihilatorFactors`](Annihilators/AnnihilatorFactors.lean) | `divisor_test` rules out every proper positive-degree divisor of the minimal annihilator. |
| [`AnnihilatorRemainder`](Annihilators/AnnihilatorRemainder.lean) | `divides_modulus` proves the selected polynomial divides the original modulus by comparing its action with the remainder. |
| [`AnnihilatorIrreducible`](Annihilators/AnnihilatorIrreducible.lean) | `field` gives a valid field presentation from each nonzero principal ideal of a monic quotient over a prime. |
| [`AnnihilatorPoint`](Annihilators/AnnihilatorPoint.lean) | `product_at` matches multiplication in the selected field at the two polynomial widths. |
| [`AnnihilatorPowers`](Annihilators/AnnihilatorPowers.lean) | `point_power` evaluates monomials at the class of X. |
| [`AnnihilatorRoot`](Annihilators/AnnihilatorRoot.lean) | `root` gives the m-th power identity for the selected factor of X^m−1. |
| [`AnnihilatorShift`](Annihilators/AnnihilatorShift.lean) | `period` shows that the shift X^j in the cyclic quotient has period dividing m. |
| [`AnnihilatorDigits`](Annihilators/AnnihilatorDigits.lean) | `trunc_next` appends the next base-p digit by field addition of a scaled monomial. |
| [`AnnihilatorTranslate`](Annihilators/AnnihilatorTranslate.lean) | `translated` sums a fixed increment through i shifts using its multiplier i mod p. |
| [`AnnihilatorFrobenius`](Annihilators/AnnihilatorFrobenius.lean) | `iterate_add` and `iterate_basis` propagate a Frobenius period to sums and powers of X. |
| [`AnnihilatorSpan`](Annihilators/AnnihilatorSpan.lean) | `iterate_field` extends the fixed-point identity from the class of X to every field element. |
| [`AnnihilatorUpper`](Annihilators/AnnihilatorUpper.lean) | `degree_le` bounds the degree of a selected factor of X^(p^d−1)−1 by d. |
| [`AnnihilatorInvariant`](Annihilators/AnnihilatorInvariant.lean) | `fixes_residue` proves invariance under the shift by p^e−1 for the selected irreducible of degree e. |
| [`AnnihilatorSieve`](Annihilators/AnnihilatorSieve.lean) | `growth` bounds the coefficient width for adjoining the next binomial in the sieve. |
| [`AnnihilatorNonzero`](Annihilators/AnnihilatorNonzero.lean) | `sieve_member` proves the product of the smaller-degree binomials remains nonzero in the quotient. |
| [`AnnihilatorCofactor`](Annihilators/AnnihilatorCofactor.lean) | `cofactor_lt` bounds the code obtained by omitting one binomial. |
| [`AnnihilatorMultiple`](Annihilators/AnnihilatorMultiple.lean) | `multiple` gives an explicit cofactor for every element of the sieve ideal and every positive index used. |
| [`AnnihilatorDisjoint`](Annihilators/AnnihilatorDisjoint.lean) | `disjoint` excludes nonzero residues both fixed by X^j and in the image of X^j−1 when p divides m+1. |
| [`AnnihilatorLower`](Annihilators/AnnihilatorLower.lean) | `degree_ge` uses the sieve and the shift identity to exclude all smaller degrees. |
| [`Existence`](Annihilators/Existence.lean) | `WordField.existence_closed` proves in iPRA that the first monic irreducibility search gives a valid field at every prime and positive degree. |

## Generators and norms

| Module | Result |
|---|---|
| [`Quadratic`](Quadratic.lean) | Construct the quotient by a rootless quadratic and evaluate the basis square. |
| [`GeneratorPowers`](GeneratorPowers.lean) | Exclude small powers of a generator from the prime subfield. |
| [`QuadraticGenerator`](QuadraticGenerator.lean) | Recover the two nonzero digits of a generator and produce one by bounded search. |
| [`ConjugateSquare`](ConjugateSquare.lean) | Frobenius sends a nonscalar with scalar square to its additive inverse. |
| [`EvenScalarSquare`](EvenScalarSquare.lean) | In an even degree extension of an odd prime field, `scalar_square_pair` computes b and t with b² = x and bt = 1 for any nonzero scalar x. |
| [`InertScalarSquare`](InertScalarSquare.lean) | If X² + δ has no root modulo the odd prime p, `inert_square_pair` gives a square root b of −δ, its inverse and b + b^p = 0 in any even degree word field. |
| [`WordSyntheticQuotient`](WordSyntheticQuotient.lean) | Evaluate words of radix r by a Horner scan. For a word of length L + 1, `quotient_at` reads digit i of the synthetic quotient as the first L − i steps at the division point. Quotient digits use radix p^d. |
| [`WordSyntheticDivision`](WordSyntheticDivision.lean) | The identity `balance` compares scans at x and y. When both points are roots and y ≠ x, `quotient_root` proves that y is a root of the quotient by X − x. |
| [`WordSyntheticRecovery`](WordSyntheticRecovery.lean) | For a bounded word, `recover_zero` uses a zero quotient and vanishing at the division point to recover the zero word from consecutive Horner values. |
| [`WordRootRows`](WordRootRows.lean) | The predicate `points` records a bounded list of distinct field elements. Theorem `quotient_roots` preserves the first L roots after synthetic division at the last of L + 1 points. |
| [`WordRootBound`](WordRootBound.lean) | For 1 ≤ r ≤ p^d, `zero_of_word_roots` proves that a word below r^N vanishing at N distinct field points is zero. Theorem `zero_of_roots` takes r = p, with no condition N ≤ d. |
| [`SeparableWord`](SeparableWord.lean) | For a valid field word of degree `d ≥ 2`, `pderiv_member` shows that the derivative word represents a nonzero element. If the derivative vanished, `dvd_exponent_of_pderiv_zero` would force `p` to divide every positive period of the class of `X`. |
| [`ConjugateNorm`](ConjugateNorm.lean) | Multiply a sum by its conjugate to evaluate the norm. |
| [`QuadraticNorm`](QuadraticNorm.lean) | Compute the generator norm from its two base-p digits. |
| [`QuadraticNormOrder`](QuadraticNormOrder.lean) | Prove that the norm has order p − 1 for an arbitrary defining constant. |
| [`QuadraticNormInverse`](QuadraticNormInverse.lean) | Produce a pair of positive digits and an inverse of the quadratic form modulo p. |
| [`ScalarOrder`](ScalarOrder.lean) | Read powers of a scalar word as residues and test an inverse for early returns. |
| [`FiniteFieldSubspaceSplitting`](FiniteFieldSubspaceSplitting.lean) | Concrete `𝔽_p^N` subspace lattice in `PackedRectangle` coordinates (41 theorems): pivot functionals, Steinitz frame extension, greedy basis & relative complement, cardinality `p^d`, dimension uniqueness/monotonicity, full-frame `basisChange`, modular law, Grassmann identity, and 2D two-flag cell dimension identity. |
| [`FiniteFieldTwoFlagBruhat`](FiniteFieldTwoFlagBruhat.lean) | Finite-field flags, adapted bases, modular-law cell complements, and Bruhat joint-stabilizer entry vanishing (33 theorems, `grh=0`): subspace invariance & block-triangular conjugation, constructive flag basis `flagBasis_spec` and `flag_stabilizer_{entry_zero,iff}`, modular-law cell complement `cellComplement_spec`, and masked-span / two-flag joint-stabilizer vanishing (`coord_vanish_outside_cols`, `coord_vanish_of_mem_masked_span`, `twoFlag_joint_stabilizer_entry_zero`). |
| [`FiniteFieldTwoFlagCommonBasis`](FiniteFieldTwoFlagCommonBasis.lean) | Concrete lex-ordered 2D common-splitting basis of two finite-field flags (15 theorems, `grh=0`): intersection-dimension table and cell frame/width (`twoFlagDimTable_at`, `twoFlag_gridZero{Left,Top}`, `twoFlag_dimTable_{right,bottom}_edge`, `twoFlag_gridSupermod`, `twoFlag_cell_spec`, `cellWidth_eq_cellDim`), quantifier-free span reflection (`spansAllB_iff`), and `twoFlagBasis ∈ GL_N(𝔽_p)` with cell lookup (`twoFlagBasisIter_prefix`, `twoFlagBasis_step_inv`, `twoFlagBasis_row_prefix_spans`, `twoFlagBasis_spec`, `colCellIdx_spec`, `colCellIdx_eq_of_interval`). |
| [`FiniteFieldTwoFlagRectangles`](FiniteFieldTwoFlagRectangles.lean) | Rectangular cell-subset selection and concrete two-flag joint-stabilizer equivalence over `twoFlagBasis` (8 theorems, `grh=0`): `selectRect_width_eq`, `embedRectCoord_spec`, `restrictRectCoord_embed_eq`, `twoFlag_rect_spans`, `twoFlag_col_subset_spans`, `twoFlag_rect_coord_vanish`, `twoFlag_concrete_joint_stabilizer_entry_zero`, and `twoFlag_concrete_joint_stabilizer_iff`. |
| [`FiniteFieldBlockTriangular`](FiniteFieldBlockTriangular.lean) | `GL_N(𝔽_p)` closure, concrete frame/GL counts, 2×2 block-upper-triangular subgroup cardinality, and unipotent coset permutations (21 theorems, `grh=0`): `isGL_{of_left_inv,iff_basisChange,unit,mul,inv,conjugate_iff}`, `frameCount_{zero,succ,eq_qFalling}`, `glCount_eq_glOrder`, `triangular_{mul_triangular,unit,blocks,injective,isGL_iff}`, `blockUpper2_{iff_triangular,gl_card}`, and `unipotent_{right_mul,left_mul,left_coset_permutes,right_coset_permutes}`. |
| [`FiniteFieldMaskedBlockTriangular`](FiniteFieldMaskedBlockTriangular.lean) | Row-masked vector/rectangle cardinality, composition block lookup `blockOf`, masked block-upper-triangular `GL` cardinality and parabolic specialization, and subgroup closure under transitive masks (17 theorems, `grh=0`): `rowMaskVecInd_{cases,eq_one_iff}`, `rowMaskRectInd_eq_one_iff`, `rowMask{Vec,Rect}_card`, `blockOf_{lt,eq_of_interval,succ_lt,succ_ge}`, `sum_colRowMask_eq_maskedColRows`, `maskedBlockUpperInd_eq_one_iff`, `maskedBlockUpper_succ_iff`, `maskedBlockUpper_gl_card`, `parabolic_gl_card`, and `maskedBlockUpper_{unit,mul,inv}`. |
| [`FiniteFieldTwoFlagStabilizer`](FiniteFieldTwoFlagStabilizer.lean) | Concrete two-flag joint stabilizer in `GL_N(𝔽_p)` bridged to `Combinatorics.TwoFlagStabilizer.twoFlagStabOrder` (18 theorems, `grh=0`): `lexCellWidth_at`, `lexDomMask_{at,isBool,isTransitive,forbidden_iff}`, `compSum_lexCellWidth_row`, `compProdGLOrder_lexCellWidth`, `maskedColRows_lexDomMask`, `maskedUpperArea_lexDomMask`, `maskedBlockUpper_twoFlag_card`, `conjugate_{mul_compat,frameInverse}`, `rank_conjInd_eq`, `compSum_twoFlag_eq_iter`, `blockOf_twoFlag_eq_colCellIdx`, `twoFlagJointStabInd_eq_one_iff`, and `twoFlag_joint_stabilizer_{card,inv}`. |
| [`FiniteFieldParabolicOrbit`](FiniteFieldParabolicOrbit.lean) | Concrete single-flag parabolic stabilizer, two-flag orbit-size factorizations, and unipotent coset sum invariance in `GL_N(𝔽_p)` (18 theorems, `grh=0`): `flagStepWidth_at`, `compSum_flagStepWidth_eq_{dim,iter}`, `flagStabInd_eq_one_iff`, `flag_stabilizer_{card,mul,inv}`, `twoFlag_{row,col}Sum_eq_flagStepWidth`, `flag_stabilizer_card_eq_{row,col}Parabolic`, `concrete_parabolic_twoFlag_orbit_{row,col}`, `concrete_gl_parabolic_card`, `conjUnipotent_isGL`, `conjugate_mul_conjUnipotent`, and `unipotent_right_coset_{signed,rational}_sum_eq`. |
| [`FiniteFieldStrictBlockCancellation`](FiniteFieldStrictBlockCancellation.lean) | Primary-weight signed cancellation, contiguous diagonal-block algebra, and embedded middle-block unipotent shear `midUnipotent` over `conjugate p N L P A` (16 theorems, `grh=0`): `primaryZB_val`, `primary_conjugate_eq`, `primary_distinct_mul_zero`, `primary_twoBlock_weighted_cancel`, `primary_weighted_right_coset_cancel`, `diagBlock_{lt,at,unit,mul_of_blockUpper,split_is_triangular}`, `midUnipotent_{isGL,entry_cases,isMaskedBlockUpper}`, `mul_midUnipotent_{entry_unchanged,diagBlock_mid}`, and `midUnipotent_coset_primary_cancel`. |
| [`FiniteFieldTwoFlagCancellation`](FiniteFieldTwoFlagCancellation.lean) | Right-multiplication bijection, subgroup coset-vanishing reduction, and concrete split-row/split-column strict-block cancellation over `twoFlagJointStabInd F G` (12 theorems, `grh=0`): `mulRight_permutes`, `subgroup_signed_sum_{mul_right_eq,zero_of_coset_zero}`, `twoFlag_jointStab_mul_right_closed`, `twoFlag_row_split_{sum_eq,blockOf_bounds,midUnipotent_mem,low_blocks_zero,other_rows_unchanged,same_col_entries_unchanged}`, and `twoFlag_split_{row,col}_stabilizer_cancel`. |
| [`FiniteFieldTwoFlagPrimaryPairing`](FiniteFieldTwoFlagPrimaryPairing.lean) | Concrete flag diagonal-block primary weights, `midUnipotent` factorization, and two-flag primary-pairing vanishing over `twoFlagJointStabInd F G` (12 theorems, `grh=0`): `zprod_extract_factor`, `flagDiagBlock_{unit,mul,conjugate_twoFlagBasis}`, `primaryValue_flagDiagBlock_eq_twoFlag`, `twoFlag_row_split_midUnipotent_flagDiagBlock_G_{unit,unchanged}`, `flagPrimaryProd_val`, `twoFlag_row_split_midUnipotent_flagPrimary_factor`, and `twoFlag_primary_pairing_{split_row,split_col,distinct_matched}_zero`. |
| [`FiniteFieldBlockDiagFactorization`](FiniteFieldBlockDiagFactorization.lean) | Masked block-upper-triangular diagonal-product factorization and cleared primary squared sums (12 theorems, `grh=0`): `filtered_signed_sum_eq`, `conj_signed_sum_eq`, `twoFlag_jointStab_signed_sum_to_mbu`, `survivors_eq_glOrder`, `primary_{raw,gl}_sq_sum_cleared`, `mbuDiagBlock_triangular_{prefix,last}`, `mbuDiagProdZB_triangular_succ`, `maskedBlockUpper_diag_prod_sum{,_step}`, and `maskedBlockUpper_primary_sq_sum_cleared`. |
| [`FiniteFieldTwoFlagPairingEvaluation`](FiniteFieldTwoFlagPairingEvaluation.lean) | Concrete two-flag primary-pairing evaluation, full dichotomy, and squarefree self-pairing dichotomy over `Stab(F) ∩ Stab(G)` (14 theorems, `grh=0`): `zprod_reindex_bij`, `subBlock_{lt,at,mul_of_support}`, `twoFlag_cellDim_swap_eq`, `unsplit_row_col_interval_eq`, `unsplit_flagDiagBlock_{G_conjugate_twoFlag,F_G_conjugate}`, `twoFlag_primary_pairing_{split_row_offDiag,split_col_offDiag,unsplit_mismatch}_zero`, `twoFlag_primary_pairing_unsplit_matched_cleared`, `twoFlag_primary_pairing_dichotomy`, and `twoFlag_squarefree_self_pairing_dichotomy`. |
| [`FiniteFieldInducedFlagFunctions`](FiniteFieldInducedFlagFunctions.lean) | Left-translated flags, induced flag primary class functions, full `GL_N(𝔽_p)` inner-product reduction, missing-label orthogonality, and cleared squarefree self-pairing norm (16 theorems, `grh=0`): `transFlag_{isFlag,dim_eq,stepWidth_eq,preserves_iff,flagStab_eq,eq_base_iff,flagDiagBlock_conjugate,flagPrimaryProd_eq}`, `mulLeft_permutes`, `conj_permutes`, `inducedFlagPrimary_{at_unit,conjugate_eq,zero_of_not_isGL,inner_eq_twoFlag_sum,orthogonal_of_missing_label,squarefree_self_norm_cleared}`. |
| [`FiniteFieldFlagOrderIndependence`](FiniteFieldFlagOrderIndependence.lean) | Bruhat double-coset characterization `Stab(F) · K_0 · Stab(G)`, exact fiber cardinality `|Stab(F) ∩ Stab(K_0 · G)|`, permuted-order cleared pairing equality, and exact pointwise order-independence of induced squarefree flag primary functions (13 theorems, `grh=0`): `transFlag_{mul_eq,twoFlagDimTable_doubleCoset_eq,cellDim_doubleCoset_eq}`, `blockPermMat_spec`, `permWitness_{isGL_and_dimTable,unsplit_and_rowMatch}`, `doubleCoset_{iff_unsplit_match,fiber_card,stab_sum_eq}`, `parabolicStabOrder_perm_eq`, `inducedFlagPrimary_permuted_pairing_cleared`, `zt_sum_sq_eq_zero_iff`, `inducedFlagPrimary_order_independent`. |
| [`FiniteFieldStandardFlag`](FiniteFieldStandardFlag.lean) | Concrete standard coordinate flags `stdFlag w`, unconditional flag-choice independence, identity-matrix evaluation & parabolic factorization, pigeonhole/missing-pair/distinct-length orthogonality, and full Gram dichotomy on `GL_N(𝔽_p)` (19 theorems, `grh=0`): `coordSubspace_{isSubspace,dim_eq}`, `stdFlag_{isFlag,dim_eq,stepWidth_eq,preserves_iff_mbu,flagStab_eq_mbu}`, `flag_mem_iff_transFlag_stdFlag`, `stdFlag_flagPrimaryProd_eq_diagBlock`, `inducedFlagPrimary_eq_stdFlag`, `primaryValue_at_unit_{linear_one,other}`, `inducedFlagPrimary_stdFlag_at_unit_parabolic`, `flagPrimaryProd_stdFlag_at_unit_zero_of_non_linear`, `boundedInjective_missing_of_lt`, `inducedFlagPrimary_orthogonal_of_{missing_pair,missing_pair_right,ne_len}`, `stdFlag_inducedFlagPrimary_gram_dichotomy`. |
| [`FiniteFieldAllowedPacketBudget`](FiniteFieldAllowedPacketBudget.lean) | Signed-to-rational bridge & `swapZero` bijection, normalized `GL_N(𝔽_p)` rational Gram dichotomy, scalar-scaled cyclic vectors & `E_L`-projected Gram dichotomy, identity-at-zero reindexing, and grouped `GL_N(𝔽_p)` packet budgets (41 theorems, `grh=0`): `subst_ztToRat`, `ztToRat_{wellFormed,ofNat,zero,congr,add,mul,sum,of_cleared_eq}`, `ztToRatBody_at`, `subst_swapZero`, `swapZeroBody_at`, `swapZero_{zero,target,other,lt,invol,permutes}`, `rationalSum_swapZero`, `parabolicStabOrder_{pos,congr_width}`, `subst_normInducedFlagPrimary`, `normGramBody_at`, `normInducedFlagPrimary_at_unit{,_zero_of_non_linear}`, `mulRightBody_at`, `rationalSum_mul_right`, `stdFlag_norm_gram_dichotomy`, `scaledCyclicBody_{at,unitInvariantAll}`, `ratProdBody_at`, `cyclicPairingSum_scaledCyclic_mul_projector`, `normInducedFlagPrimaryBody_at`, `stdFlag_cyclic_gram_dichotomy`, `reindexUnitRow_{at,at_zero,unitInvariantAll}`, `readoutGramSum_reindexUnitRow`, `cyclicPairingSum_reindexUnitRow_mul_projector`, `gl_grouped_packet_budget`, `gl_degree_weighted_packet_budget`. |
