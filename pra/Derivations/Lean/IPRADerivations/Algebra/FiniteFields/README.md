# `Algebra/FiniteFields`

Back to [Algebra](../README.md).

The field is represented by base-`p` coefficient words modulo a monic irreducible polynomial. All proofs below derive statements in object iPRA. The representation uses [polynomial words](../PolynomialWords/README.md). Existing clients can keep using the namespace `LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField`.

## Proof guide

- [Identify the constant coefficient of the supported primary companion](Words/PrimaryCompanionConstant.lean).
- [Evaluate the primary sum at a prescribed constant coefficient](Words/PrimaryCompanionSlice.lean).
- [Preserve primary weights under transpose](Words/PrimaryTranspose.lean).
- [Transport a primary test by a change of basis](Words/PrimaryConjugation.lean).
- [Cancel the first-row average with a proper companion block](Words/PrimaryLine.lean).
- [Cancel along the line radical in an adapted basis](Words/PrimaryProperLine.lean).
- [Pack sums and products](Words/PacketArithmetic.lean). A product of two words of width `d` fits in width `d + d`, so the wider field calculation gives the same reduced product.
- [Words](Words/Product.lean) gives the field operations. The [period](Words/Period.lean) and [order arithmetic](Words/Orders.lean) lead to a [generator](Words/Generator.lean), [roots of given order](Words/OrderRoot.lean), [the prime subfield](Words/PrimeField.lean) and [additive Frobenius](Words/FrobeniusAdd.lean).
- The [scalar action](Words/ScalarAction.lean) is computed digitwise. [Build the matrix of multiplication](Words/MultiplicationMatrix.lean) and [count the matrices commuting with the companion](Words/MatrixChart.lean). [Count the lifts for a direct sum](Words/CompanionBlocks.lean) and [invert the companion outside the polynomial X](Words/CompanionInverse.lean). [Split a new map](Words/CompanionSplitting.lean), [test whether it extends a frame](Words/CompanionExtension.lean) and [count all frames](Words/CompanionFrameCount.lean). [Recover the dimension](Words/CompanionDimension.lean) and [select a basis](Words/CompanionBasis.lean). [Count distinct frame images](Words/CompanionImageCount.lean) by a Gaussian binomial coefficient. [Define primary weights](Words/PrimaryWeight.lean). [Separate distinct primary supports](Words/PrimarySeparation.lean) and [identify the companion of the identity](Words/CompanionOne.lean). [Sum primary values over an arbitrary off-diagonal block](Words/PrimaryTriangular.lean). [Compute the primary weight of a row companion](Words/PrimaryCompanion.lean). [Compute the norm exponent](Words/NormIndex.lean) and [its fibers](Words/NormResidue.lean).
- [Orbits](Orbits/OrbitColumns.lean) gives the row and column counts for cyclicity. [Reading an orbit](Orbits/OrbitRead.lean) uses the coefficient representation. [Multiply polynomial words](Orbits/OrbitWordProduct.lean), [choose a least vanishing word](Orbits/OrbitMinimalWord.lean) and [obtain its quotient field](Orbits/OrbitMinimalField.lean). [Evaluate the quotient in the ambient field](Orbits/OrbitMinimalEmbedding.lean), [identify its Frobenius orbit](Orbits/OrbitMinimalFrobenius.lean) and [separate its conjugates](Orbits/OrbitMinimalDistinct.lean). [Split the orbit product](Orbits/OrbitProductSplit.lean) and [express the norm by the minimal constant coefficient](Orbits/OrbitMinimalConstant.lean). [Count the exponent fibers](Orbits/OrbitExponentLabels.lean).
- [Monic polynomials](Monic/MonicCode.lean) encode the product over a Frobenius orbit and [descend to the prime field](Monic/MonicDescent.lean).
- [Annihilators](Annihilators/AnnihilatorLeast.lean) give [irreducibility](Annihilators/AnnihilatorIrreducible.lean) and [existence of a field in every positive degree](Annihilators/Existence.lean).

## Kernels in prime coordinates

For `WY = YU`, assume `p^l` maps from the companion to `U` on `l`
coordinates. [Count the kernel vectors](Words/CompanionKernelDimension.lean)
as `q^b` for `q = p^f` and recover the prime nullity `f b`.

For `f h` excess rows and a full count for `Wᵀ`, [count images](Words/CompanionKernelImages.lean)
from `j` companion copies in `ker Y` and `ker Yᵀ` by the Gaussian
coefficients with upper indices `b` and `b+h`.
[Specialize to transposed companion blocks](Words/CompanionKernelPair.lean)
for `U` and `W`.

[Replace each scalar by its transposed multiplication matrix](Words/FieldRectangle.lean).
The resulting blocks commute with the transposed companion, so the
two counts apply for every `(n+h) × n` matrix of field elements.

[Weight the two counts](Words/FieldImageCounts.lean) by powers of
`z` with `z² = q`. For `z = p^b`, `h = T+1` and `μ ≥ b(Ti+i²)`,
[sum row `i` of the integral table](Words/FieldImageTransfer.lean)
against the weighted target counts to obtain `p^μ` times the
weighted source count.

For any positive coefficient modulus, [split the right multiplications](Words/FieldImageAction.lean)
between the target term and the coefficient. Under the same field and
scale conditions, the [packed vector sum](Words/PackedImageAction.lean)
equals the result of `i` steps scaled by the weighted source count and `p^μ`.

For each valid presentation, [choose an invertible pairing](Words/FieldHankel.lean)
that works for every scalar, including in degree one. If `Y` expands
an `r × s` matrix and `Z` expands its field transpose, [apply the
pairing in each coordinate](Words/FieldRectangleTranspose.lean)
to obtain `Yᵀ K_r = K_s Z` and the corresponding equivalence of
kernel tests.

For a prime `p` coprime to `D`, [choose the field by the order
of `−p`](Words/OppositeOrderAction.lean). If a power of two divides
`D` but does not divide `p+1`, this gives a square field size, an element of
order `D` and a packed action at any precision `p^K`.

[Count images in the kernel of the field transpose](Words/FieldTransposeIncidence.lean)
by expanding the transposed matrix. The pairing matches the resulting
images with those killed by the transpose of the original expansion.

Keep the ambient image lists fixed and [test each representative
against an expansion](Words/FieldIncidenceSum.lean) of the input matrix
on the source side and of its field transpose on the target side.
[Apply the triangular row](Words/FieldIncidenceAction.lean) to
the resulting vector sums using a single input and right factor.

[Extend a selected image representative to a basis](Words/CompanionFrameCompletion.lean)
for transposed companion blocks. The basis and inverse intertwine the
ordinary and transposed actions in opposite directions.

[Read the field entries back](Words/FieldRectangleRecovery.lean)
from the expansion. At minimal depth the [leading test](Words/FieldCosetTest.lean)
vanishes at positive depth and gives the incidence bit at depth zero.
[Coordinate lifts](Words/FieldCosetPowers.lean) give the same result
for every positive modulus divisible by the prime.

[Change input coordinates by the pairing](Words/FieldCosetAdjustment.lean)
so that the completed basis commutes with the dual companion action.
[Read one column from each block](Words/FieldRectangleDecode.lean)
to [recover field matrices for the basis and inverse](Words/FieldCosetDecode.lean).

[Lift the basis in prime coordinates](Words/FieldCosetLift.lean)
to any positive precision. Every action commuting with the lifted
basis also commutes with its computed inverse.

The [matrix of a product](Words/MatrixAction.lean) and the
[scalar action on rectangles](Words/FieldRectangle.lean) work over a
monic quotient of a composite residue ring.
[Lift coefficients before expanding the matrix](Words/MonicMatrixLift.lean)
and [recover words from commuting blocks](Words/MonicBlockDecode.lean).
This gives [the lifted coset basis and inverse](Words/MonicCosetLift.lean)
with the prescribed reduction at every positive precision.

For one response per field matrix, [read the incidence array](Words/FieldResponseGrid.lean),
[sum its rows and columns](Words/FieldResponseRows.lean) and
[transfer the total responses](Words/FieldResponseTransfer.lean).

See the [module catalog](MODULES.md) for individual theorems.

## Scalar square roots in even degree

In odd characteristic, [EvenScalarSquare](EvenScalarSquare.lean)
computes a square root of each nonzero scalar and its inverse in
the given even degree field. If `X² + δ` has no root modulo `p`,
[InertScalarSquare](InertScalarSquare.lean) applies this to `−δ`
and proves that Frobenius negates the root.

## Quadratic fields

When `X² + c` has no root modulo the prime `p`, [Quadratic](Quadratic.lean) builds the extension with lower word `c mod p`. [Small powers of generators](GeneratorPowers.lean) lie outside the prime field under an order bound. In degree two this forces [both digits of a generator](QuadraticGenerator.lean) to be positive.

For digits `x, y`, the [generator norm](QuadraticNorm.lean) is `x² + c y²` modulo `p`. This follows from the [Frobenius action](ConjugateSquare.lean) and [difference of squares](ConjugateNorm.lean).

The norm has [order p − 1](QuadraticNormOrder.lean). The [inverse norm construction](QuadraticNormInverse.lean) chooses both digits and a prime-to-p inverse by bounded programs.

[Scalar order](ScalarOrder.lean) converts an order in the extension into a test on ordinary powers. In particular, an inverse of the primitive norm has no positive return before `p − 1`.

## Signed evaluation over the residue field

[SignedFrobenius](Words/SignedFrobenius.lean) tracks the exponent of
a root of unity and the alternating conjugates of `b` when `b + b^p = 0`.
[SignedEvaluation](Words/SignedEvaluation.lean) transports a zero of
`A(y) + b C(y)` along these conjugates. At the same `y`, two distinct
second coordinates [force both terms to vanish](Words/SignedSeparation.lean).
For `b² = −δ`, [InertPairEvaluation](Words/InertPairEvaluation.lean)
deduces distinctness from rootlessness of `X² + δ` modulo `p`.

## A root bound independent of extension degree

[WordRootBound](WordRootBound.lean) proves that a word below `r^N`
vanishing at `N` distinct points is zero for `1 ≤ r ≤ p^d`.
The [synthetic quotient](WordSyntheticQuotient.lean) has field
elements as coefficients even when the input uses base `p`.
The [division identity](WordSyntheticDivision.lean) preserves
[every other root](WordRootRows.lean). A zero quotient and a zero
at the division point [recover the zero word](WordSyntheticRecovery.lean).

## A polynomial test on unit cycles

[UnitPowerInputs](Words/UnitPowerInputs.lean) specifies `z` of order
`D` and `b` with `b + b^p = 0` and `b ≠ b^p`. For every reduced
residue label take [the corresponding power of z](Words/UnitPowerVector.lean).
Test `A(y) + b C(y) = 0` once per `p²` cycle for any representative
cost. [UnitPowerTest](Words/UnitPowerTest.lean) gives both polynomial
zeros at every point. For base-`p` words of width `φ(D)`, use
[`zero_of_test`](Words/UnitPowerSeparation.lean) to conclude `A = C = 0`.

## Evaluation in prime coordinates

[ScanPrefix](Words/ScanPrefix.lean) tracks how one new coefficient
changes each output digit. [ScanMatrix](Words/ScanMatrix.lean)
places the digits of `b x^j` in column `j`. Use two multipliers,
`1` and `b`, to form the [signed matrix](Words/SignedMatrix.lean).
Its product with a column of length `2L` reads `A(x) + b C(x)`
from two halves of length `L`.

## The signed orbit matrix

[UnitPowerMatrix](Words/UnitPowerMatrix.lean) uses `p²` to choose the
same leaders at any coefficient modulus `q`. At `q = p` the blocks
read the signed polynomial test. [UnitPowerBasis](Words/UnitPowerBasis.lean)
deduces a trivial column kernel and, given the dimension identity,
an inverse. At every modulus `p^k` with `k ≥ 1`, any bounded square
matrix reducing to this exact residue matrix has an inverse reducing
to the residue inverse.

## Reducing one signed block

For `p ∣ q` and `p,q ≥ 2`, [MonicPowerAgreement](Words/MonicPowerAgreement.lean)
compares powers of matching words in monic quotients of positive
degree. [MonicScanMatrix](Words/MonicScanMatrix.lean) compares columns
at matching arguments and weights. For `q = p^k` with `k ≥ 1`,
[MonicSignedMatrix](Words/MonicSignedMatrix.lean) projects the block
at `Z^u,B` to the block at `z^u,b` in the residue field, for every `u`.

## Projecting the signed matrix

[UnitPowerProjection](Words/UnitPowerProjection.lean) reduces each
block at the same `p²` cycle leader for every precision. The projection
needs the signed orbit data and two bounded words with matching residues.
Given the dimension identity, `monic_basis` also supplies the inverse
and its reduction modulo `p`.

## Reading signed values at full precision

[MonicWordLaws](Words/MonicWordLaws.lean) supplies the ring identities
and bounds for [Horner scans](Words/ScanPrefix.lean),
[weighted matrices](Words/ScanMatrix.lean) and
[signed matrices](Words/SignedMatrix.lean) in a monic quotient.
[UnitPowerReading](Words/UnitPowerReading.lean) reads each output
block and each digit at the original coefficient modulus, including
a composite prime power.

## Even extension degrees

[EvenExtension](Words/EvenExtension.lean) takes prime `p` and `H ≥ 1`
with `p ∤ H`. Twice the order of `p` modulo `H` always works. If a
power of two dividing `H` misses `p+1`, the order of `−p` modulo `H`
already gives an even `c ≥ 2` with `H ∣ p^c − 1`.

## Polynomial applications

- [`CyclotomicRoots.lean`](CyclotomicRoots.lean): modular equivalence `rmod(X^j − 1) = 0 ↔ x^j = 1` (`power_of_rmod`, `rmod_of_power`), unit property of roots (`member_of_root`), iterated Frobenius (`frobenius_iter`, `power_pred_pw`), and Bézout gcd powers (`power_comb`, `power_gcd`).
- [FormalDerivative](FormalDerivative.lean) proves the product rule and derives `p ∣ g` from `LQ = X^g − 1` and `L′Q = 0` modulo `L` under the word bounds. This excludes a repeated factor for `g,K ≥ 1` and `g ∣ p^K − 1`.
- [SeparableWord](SeparableWord.lean) applies the derivative calculation to `g = p^d − 1` in a valid field of degree `d ≥ 2`. The derivative is a nonzero field element.
- [`FrobeniusDegree.lean`](FrobeniusDegree.lean): Frobenius degree divisibility over `WordField`: `x^(p^K) = x` implies `e ∣ K` (`degree_dvd_of_frobenius_fix`), and `x^g = 1` with `1 ≤ g ∣ p^K − 1` implies `e ∣ K` (`degree_dvd_of_power_one`).
- For positive `m, k`, the root count for `X^m − 1` in the degree-`k` field is `gcd(m, p^k − 1)`. The [divisibility test](RootDegreeBridge.lean) gives an [upper bound](RootDegreeUpper.lean). Tracking the residual product gives the [matching lower bound](RootDegreeLower.lean).

## Subspaces and splitting over `𝔽_p`

- [`FiniteFieldSubspaceSplitting.lean`](FiniteFieldSubspaceSplitting.lean) (41 theorems, `grh=0`): concrete linear algebra of subspaces of `𝔽_p^N` in `PackedRectangle` column coordinates — pivot functionals (`pivotRow_spec`, `dualRow_mul_eq_unit`), Steinitz 1-step frame extension and trivial-kernel injectivity (`steinitz_extend`, `frameTest_zero`, `frame_of_trivial_kernel`), constructive greedy basis and relative complementation (`extendFrameIn_spec`, `subspaceBasis_spec`, `relativeComplement_spec`), exact cardinality `p^d` and dimension uniqueness/monotonicity (`subspace_card_eq_pw`, `frame_dim_unique`, `subspace_dim_le_of_subset`, `subspace_eq_of_subset_dim_eq`), full-frame `basisChange_of_full_frame`, intersection/sum lattice and modular law (`spanInd_isSubspace`, `interInd_isSubspace`, `sumInd_isSubspace`, `subspace_modular_law`), direct-sum framing, Grassmann's dimension formula, and the 2D two-flag cell inclusion-exclusion dimension identity (`directSum_frame_of_disjoint`, `grassmann_dim_eq`, `twoFlag_cell_dim_eq`).
- [`FiniteFieldTwoFlagBruhat.lean`](FiniteFieldTwoFlagBruhat.lean) (33 theorems, `grh=0`): finite-field subspace invariance, adapted flag bases, modular-law cell complements, and Bruhat joint-stabilizer entry vanishing in `PackedRectangle` coordinates — column/conjugation helpers (`entry_colVec_eq`, `colVec_mul_eq`, `entry_unit_col`, `col_eq_zero_iff`, `mul_horizontal_zero_right`, `col_horizontal_eq_left`, `inv_mul_basis_col`, `coord_eq_of_mul_basis`, `entry_conjugate_eq`), invariance & block-triangularity (`preservesSubspace_{at,of_cols,unit,mul,inter,sum}`, `coord_lower_zero_iff`, `preservesSubspace_iff_conjugate_lower_zero`, `conjugate_eq_triangular_of_preserves`), finite flags and adapted flag bases (`isFlag_{subspace,step,zero,top,le,dim_zero,dim_top}`, `preservesFlag_at`, `flagBasis_spec`, `flag_stabilizer_{entry_zero,iff}`), modular-law cell complements (`coord_vanish_outside_cols`, `cellComplement_spec`), and masked-span coordinate vanishing & two-flag joint-stabilizer vanishing (`coord_vanish_of_mem_masked_span`, `twoFlag_joint_stabilizer_entry_zero`).
- [`FiniteFieldTwoFlagCommonBasis.lean`](FiniteFieldTwoFlagCommonBasis.lean) (15 theorems, `grh=0`): concrete lex-ordered 2D common-splitting basis `twoFlagBasis ∈ GL_N(𝔽_p)` for any pair of complete flags `F` (length `r`) and `G` (length `s`) in `𝔽_p^N` — two-flag intersection-dimension table and cell frame/width (`twoFlagDimTable_at`, `twoFlag_gridZero{Left,Top}`, `twoFlag_dimTable_{right,bottom}_edge`, `twoFlag_gridSupermod`, `twoFlag_cell_spec`, `cellWidth_eq_cellDim`), quantifier-free span reflection (`spansAllB_iff`), and cumulative lex-ordered basis construction and cell lookup (`twoFlagBasisIter_prefix`, `twoFlagBasis_step_inv`, `twoFlagBasis_row_prefix_spans`, `twoFlagBasis_spec`, `colCellIdx_spec`, `colCellIdx_eq_of_interval`).
- [`FiniteFieldTwoFlagRectangles.lean`](FiniteFieldTwoFlagRectangles.lean) (8 theorems, `grh=0`): rectangular cell-subset selection, coordinate embedding/restriction, and full concrete two-flag joint-stabilizer equivalence over `P = twoFlagBasis` and `L = twoFlagBasisInv` — `selectRect_width_eq`, `embedRectCoord_spec`, `restrictRectCoord_embed_eq`, `twoFlag_rect_spans`, `twoFlag_col_subset_spans`, `twoFlag_rect_coord_vanish`, `twoFlag_concrete_joint_stabilizer_entry_zero`, and `twoFlag_concrete_joint_stabilizer_iff`.
- [`FiniteFieldBlockTriangular.lean`](FiniteFieldBlockTriangular.lean) (21 theorems, `grh=0`): invertible matrix predicate `isGL` and group/conjugation closure (`isGL_of_left_inv`, `isGL_iff_basisChange`, `isGL_unit`, `isGL_mul`, `isGL_inv`, `isGL_conjugate_iff`), concrete frame/GL cardinality matching `qFalling` and `glOrder` (`frameCount_zero`, `frameCount_succ`, `frameCount_eq_qFalling`, `glCount_eq_glOrder`), 2×2 block-upper-triangular algebra (`triangular_mul_triangular`, `triangular_unit`, `triangular_blocks`, `triangular_injective`, `blockUpper2_iff_triangular`, `triangular_isGL_iff`), exact cardinality `glOrder p m * glOrder p t * p^(m * t)` (`blockUpper2_gl_card`), and unipotent left/right multiplication and affine coset permutations (`unipotent_right_mul`, `unipotent_left_mul`, `unipotent_left_coset_permutes`, `unipotent_right_coset_permutes`).
- [`FiniteFieldMaskedBlockTriangular.lean`](FiniteFieldMaskedBlockTriangular.lean) (17 theorems, `grh=0`): row-masked vector and rectangle reflection and cardinality (`rowMaskVecInd_cases`, `rowMaskVecInd_eq_one_iff`, `rowMaskRectInd_eq_one_iff`, `rowMaskVec_card`, `rowMaskRect_card`), composition block index `blockOf` and masked column-row sums (`blockOf_lt`, `blockOf_eq_of_interval`, `blockOf_succ_lt`, `blockOf_succ_ge`, `sum_colRowMask_eq_maskedColRows`), masked block-upper-triangular reflection, block splitting, exact `GL` cardinality, and parabolic specialization (`maskedBlockUpperInd_eq_one_iff`, `maskedBlockUpper_succ_iff`, `maskedBlockUpper_gl_card`, `parabolic_gl_card`), and subgroup closure under transitive masks (`maskedBlockUpper_unit`, `maskedBlockUpper_mul`, `maskedBlockUpper_inv`).
- [`FiniteFieldTwoFlagStabilizer.lean`](FiniteFieldTwoFlagStabilizer.lean) (18 theorems, `grh=0`): lex-flattened cell composition and dominant block mask (`lexCellWidth_at`, `lexDomMask_at`, `lexDomMask_isBool`, `lexDomMask_isTransitive`, `lexDomMask_forbidden_iff`), exact combinatorial match to `Combinatorics.TwoFlagStabilizer` (`compSum_lexCellWidth_row`, `compProdGLOrder_lexCellWidth`, `maskedColRows_lexDomMask`, `maskedUpperArea_lexDomMask`, `maskedBlockUpper_twoFlag_card`), conjugation transport on `GL_N(𝔽_p)` (`conjugate_mul_compat`, `conjugate_frameInverse`, `rank_conjInd_eq`), and concrete two-flag joint stabilizer reflection, cardinality, and inversion (`compSum_twoFlag_eq_iter`, `blockOf_twoFlag_eq_colCellIdx`, `twoFlagJointStabInd_eq_one_iff`, `twoFlag_joint_stabilizer_card`, `twoFlag_joint_stabilizer_inv`).
- [`FiniteFieldParabolicOrbit.lean`](FiniteFieldParabolicOrbit.lean) (18 theorems, `grh=0`): concrete single-flag parabolic stabilizer in `GL_N(𝔽_p)` (`flagStepWidth_at`, `compSum_flagStepWidth_eq_dim`, `compSum_flagStepWidth_eq_iter`, `flagStabInd_eq_one_iff`, `flag_stabilizer_card`, `flag_stabilizer_mul`, `flag_stabilizer_inv`), concrete two-flag marginals and parabolic/Bruhat orbit-size factorizations (`twoFlag_rowSum_eq_flagStepWidth`, `twoFlag_colSum_eq_flagStepWidth`, `flag_stabilizer_card_eq_rowParabolic`, `flag_stabilizer_card_eq_colParabolic`, `concrete_parabolic_twoFlag_orbit_row`, `concrete_parabolic_twoFlag_orbit_col`, `concrete_gl_parabolic_card`), and concrete unipotent block-shearing and right-coset signed/rational sum invariance over `conjugate p N L P A` (`conjUnipotent_isGL`, `conjugate_mul_conjUnipotent`, `unipotent_right_coset_signed_sum_eq`, `unipotent_right_coset_rational_sum_eq`).
- [`FiniteFieldStrictBlockCancellation.lean`](FiniteFieldStrictBlockCancellation.lean) (16 theorems, `grh=0`): primary-weight signed sums, conjugation invariance, and disjoint-support orthogonality (`primaryZB_val`, `primary_conjugate_eq`, `primary_distinct_mul_zero`, `primary_twoBlock_weighted_cancel`, `primary_weighted_right_coset_cancel`), contiguous diagonal-block extraction and block-upper-triangular multiplicativity/splitting (`diagBlock_lt`, `diagBlock_at`, `diagBlock_unit`, `diagBlock_mul_of_blockUpper`, `diagBlock_split_is_triangular`), and embedded middle-block unipotent shear `midUnipotent` with strict-block primary cancellation over right cosets of `conjugate p N L P A` (`midUnipotent_isGL`, `midUnipotent_entry_cases`, `midUnipotent_isMaskedBlockUpper`, `mul_midUnipotent_entry_unchanged`, `mul_midUnipotent_diagBlock_mid`, `midUnipotent_coset_primary_cancel`).
- [`FiniteFieldTwoFlagCancellation.lean`](FiniteFieldTwoFlagCancellation.lean) (12 theorems, `grh=0`): right-multiplication bijection on `GL_N(𝔽_p)` and generic subgroup coset-vanishing reduction (`mulRight_permutes`, `subgroup_signed_sum_mul_right_eq`, `subgroup_signed_sum_zero_of_coset_zero`), right-multiplication closure of the concrete two-flag joint stabilizer (`twoFlag_jointStab_mul_right_closed`), concrete split-row/split-column cell-composition geometry and `midUnipotent` shear membership/invariance over `conjugate p N L P A` (`twoFlag_row_split_sum_eq`, `twoFlag_row_split_blockOf_bounds`, `twoFlag_row_split_midUnipotent_mem`, `twoFlag_row_split_low_blocks_zero`, `twoFlag_row_split_other_rows_unchanged`, `twoFlag_row_split_same_col_entries_unchanged`), and concrete split-row and symmetric split-column strict-block cancellation over `twoFlagJointStabInd F G` (`twoFlag_split_row_stabilizer_cancel`, `twoFlag_split_col_stabilizer_cancel`).
- [`FiniteFieldTwoFlagPrimaryPairing.lean`](FiniteFieldTwoFlagPrimaryPairing.lean) (12 theorems, `grh=0`): signed product factor extraction (`zprod_extract_factor`), flag diagonal-block algebra and primary-weight invariance between `twoFlagBasis F G` and `flagBasisIter F` (`flagDiagBlock_unit`, `flagDiagBlock_mul`, `flagDiagBlock_conjugate_twoFlagBasis`, `primaryValue_flagDiagBlock_eq_twoFlag`), row-split `midUnipotent` invariance on `G`-flag diagonal blocks (`twoFlag_row_split_midUnipotent_flagDiagBlock_G_unit`, `twoFlag_row_split_midUnipotent_flagDiagBlock_G_unchanged`), concrete flag primary-product factorization (`flagPrimaryProd_val`, `twoFlag_row_split_midUnipotent_flagPrimary_factor`), and concrete two-flag primary-pairing vanishing over `twoFlagJointStabInd F G` (`twoFlag_primary_pairing_split_row_zero`, `twoFlag_primary_pairing_split_col_zero`, `twoFlag_primary_pairing_distinct_matched_zero`).
- [`FiniteFieldBlockDiagFactorization.lean`](FiniteFieldBlockDiagFactorization.lean) (12 theorems, `grh=0`): filtered and conjugation-transported signed sums (`filtered_signed_sum_eq`, `conj_signed_sum_eq`, `twoFlag_jointStab_signed_sum_to_mbu`), `GL` survivor counting and cleared primary-norm squared sums (`survivors_eq_glOrder`, `primary_raw_sq_sum_cleared`, `primary_gl_sq_sum_cleared`), diagonal-block extraction on 2×2 block-upper-triangular splits (`mbuDiagBlock_triangular_prefix`, `mbuDiagBlock_triangular_last`, `mbuDiagProdZB_triangular_succ`), and masked block-upper-triangular diagonal-product factorization and cleared primary squared sum (`maskedBlockUpper_diag_prod_sum_step`, `maskedBlockUpper_diag_prod_sum`, `maskedBlockUpper_primary_sq_sum_cleared`).
- [`FiniteFieldTwoFlagPairingEvaluation.lean`](FiniteFieldTwoFlagPairingEvaluation.lean) (14 theorems, `grh=0`): signed-product bijection reindexing (`zprod_reindex_bij`), rectangular sub-block extraction and support-preserving multiplicativity (`subBlock_lt`, `subBlock_at`, `subBlock_mul_of_support`), two-flag cell transpose/unsplit interval geometry and diagonal-block conjugation transport (`twoFlag_cellDim_swap_eq`, `unsplit_row_col_interval_eq`, `unsplit_flagDiagBlock_G_conjugate_twoFlag`, `unsplit_flagDiagBlock_F_G_conjugate`), split-row/column and unsplit-mismatch primary-pairing vanishing (`twoFlag_primary_pairing_split_row_offDiag_zero`, `twoFlag_primary_pairing_split_col_offDiag_zero`, `twoFlag_primary_pairing_unsplit_mismatch_zero`), cleared unsplit matched evaluation (`twoFlag_primary_pairing_unsplit_matched_cleared`), full primary-pairing dichotomy (`twoFlag_primary_pairing_dichotomy`), and squarefree self-pairing dichotomy (`twoFlag_squarefree_self_pairing_dichotomy`).
- [`FiniteFieldInducedFlagFunctions.lean`](FiniteFieldInducedFlagFunctions.lean) (16 theorems, `grh=0`): left-translated flag transport (`transFlag_isFlag`, `transFlag_dim_eq`, `transFlag_stepWidth_eq`, `transFlag_preserves_iff`, `transFlag_flagStab_eq`, `transFlag_eq_base_iff`, `transFlag_flagDiagBlock_conjugate`, `transFlag_flagPrimaryProd_eq`), `GL_N(𝔽_p)` left-multiplication and conjugation permutations (`mulLeft_permutes`, `conj_permutes`), induced flag primary class function properties (`inducedFlagPrimary_at_unit`, `inducedFlagPrimary_conjugate_eq`, `inducedFlagPrimary_zero_of_not_isGL`), full double-Fubini `GL_N(𝔽_p)` inner-product reduction (`inducedFlagPrimary_inner_eq_twoFlag_sum`), missing-label orthogonality (`inducedFlagPrimary_orthogonal_of_missing_label`), and cleared squarefree self-pairing norm (`inducedFlagPrimary_squarefree_self_norm_cleared`).
- [`FiniteFieldFlagOrderIndependence.lean`](FiniteFieldFlagOrderIndependence.lean) (13 theorems, `grh=0`): left-translation action and double-coset cell-dimension invariance (`transFlag_mul_eq`, `transFlag_twoFlagDimTable_doubleCoset_eq`, `transFlag_cellDim_doubleCoset_eq`), block-permutation matrix and Bruhat witness construction (`blockPermMat_spec`, `permWitness_isGL_and_dimTable`, `permWitness_unsplit_and_rowMatch`), Bruhat double-coset characterization, exact fiber cardinality and stabilizer sum (`doubleCoset_iff_unsplit_match`, `doubleCoset_fiber_card`, `doubleCoset_stab_sum_eq`), parabolic stabilizer permutation invariance (`parabolicStabOrder_perm_eq`), cleared permuted-order pairing (`inducedFlagPrimary_permuted_pairing_cleared`), zero sum-of-squares rigidity over `ℤ` (`zt_sum_sq_eq_zero_iff`), and pointwise order-independence of parabolically induced primary flag class functions on `GL_N(𝔽_p)` (`inducedFlagPrimary_order_independent`).
- [`FiniteFieldStandardFlag.lean`](FiniteFieldStandardFlag.lean) (19 theorems, `grh=0`): prefix coordinate subspaces and concrete standard coordinate flags `stdFlag w` (`coordSubspace_isSubspace`, `coordSubspace_dim_eq`, `stdFlag_isFlag`, `stdFlag_dim_eq`, `stdFlag_stepWidth_eq`, `stdFlag_preserves_iff_mbu`, `stdFlag_flagStab_eq_mbu`), unconditional flag-choice independence (`flag_mem_iff_transFlag_stdFlag`, `stdFlag_flagPrimaryProd_eq_diagBlock`, `inducedFlagPrimary_eq_stdFlag`), identity-matrix evaluation and parabolic factorization (`primaryValue_at_unit_linear_one`, `primaryValue_at_unit_other`, `inducedFlagPrimary_stdFlag_at_unit_parabolic`, `flagPrimaryProd_stdFlag_at_unit_zero_of_non_linear`), and bounded pigeonhole, missing-(label, width)-pair orthogonality, distinct-length orthogonality, and full Gram dichotomy on `GL_N(𝔽_p)` (`boundedInjective_missing_of_lt`, `inducedFlagPrimary_orthogonal_of_missing_pair`, `inducedFlagPrimary_orthogonal_of_missing_pair_right`, `inducedFlagPrimary_orthogonal_of_ne_len`, `stdFlag_inducedFlagPrimary_gram_dichotomy`).
- [`FiniteFieldAllowedPacketBudget.lean`](FiniteFieldAllowedPacketBudget.lean) (41 theorems, `grh=0`): signed-integer to normalized-rational bridge and `swapZero` involution/bijection (`subst_ztToRat`, `ztToRat_wellFormed`, `ztToRat_ofNat`, `ztToRat_zero`, `ztToRat_congr`, `ztToRat_add`, `ztToRat_mul`, `ztToRatBody_at`, `ztToRat_sum`, `ztToRat_of_cleared_eq`, `subst_swapZero`, `swapZeroBody_at`, `swapZero_zero`, `swapZero_target`, `swapZero_other`, `swapZero_lt`, `swapZero_invol`, `swapZero_permutes`, `rationalSum_swapZero`), normalized `GL_N(𝔽_p)` rational Gram dichotomy and identity evaluation (`parabolicStabOrder_pos`, `parabolicStabOrder_congr_width`, `subst_normInducedFlagPrimary`, `normGramBody_at`, `normInducedFlagPrimary_at_unit`, `normInducedFlagPrimary_at_unit_zero_of_non_linear`, `mulRightBody_at`, `rationalSum_mul_right`, `stdFlag_norm_gram_dichotomy`), scalar-scaled cyclic vectors and `E_L`-projected Gram dichotomy on `GL_N(𝔽_p)` (`scaledCyclicBody_at`, `scaledCyclicBody_unitInvariantAll`, `ratProdBody_at`, `cyclicPairingSum_scaledCyclic_mul_projector`, `normInducedFlagPrimaryBody_at`, `stdFlag_cyclic_gram_dichotomy`), and identity-at-zero reindexing (`swapZero (unit p N)`) and grouped `GL_N(𝔽_p)` packet budgets (`reindexUnitRow_at`, `reindexUnitRow_at_zero`, `reindexUnitRow_unitInvariantAll`, `readoutGramSum_reindexUnitRow`, `cyclicPairingSum_reindexUnitRow_mul_projector`, `gl_grouped_packet_budget`, `gl_degree_weighted_packet_budget`).
- [`FiniteFieldTauFunctions.lean`](FiniteFieldTauFunctions.lean) (28 theorems, `grh=0`): exponent-label fiber sums and periodic orbit sums (`expLabel_valid`, `expLabel_at_zero`, `expLabel_ne_linear_one_of_pos`, `expLabel_period`, `expLabel_sum_over_fiber`, `periodic_orbit_sum_mul`), single-block `M_m(𝔽_p)` cyclic vector `tauVec` with unit evaluation, conjugation/dilation/Frobenius-shift equivariance, and non-`GL` vanishing (`tauCoordTermZB_val`, `subst_tauSignedCoord`, `subst_tauVec`, `tauVec_at`, `tauVec_represents`, `tauVec_at_unit`, `tauVec_conjugate_eq`, `tauVec_zero_of_not_isGL`, `tauVec_dilate`, `tauVec_frob_shift`), two-block upper-triangular and weighted right-coset cancellation (`triTauBody_at`, `tauVec_twoBlock_cancel`, `rightCosetTauBody_at`, `tauVec_weighted_right_coset_cancel`), exact cyclic pairing sum and `E_{M*K}`-projected Gram dichotomy with `(p, m) = (2, 1)` handling (`tauVecBody_at`, `tauVec_prod_conjugate_at`, `tauVec_cyclicPairingSum_eq_frobShiftVec`, `tauVec_embed_cyclicPairingSum_mul_projector`, `tauVec_orthonormal_same_orbit`, `tauVec_orthogonal_diff_orbit`), and canonical parameter-free `canonicalTauVec` (`tauVec_canonical_exists`, `canonicalTauVec_embed_cyclicPairingSum_mul_projector`).
