# Finite algebras

Back to [Algebra](../README.md).

A multiplication table gives the coefficients of each product of two
basis vectors. The width and the entries can be terms of iPRA.

[RationalDifference](RationalDifference.lean) subtracts coordinate
vectors while preserving a shared clearing factor.

[MonicTensorReading](Monic/MonicTensorReading.lean) shows that the computed table
multiplies powers of a root of the [encoded monic polynomial](../PolynomialWords/MonicWordReading.lean).

[BasisOutside](Monic/BasisOutside.lean) proves that every power-basis
vector beyond the retained coordinates has the zero code.

[FullResidueKernel](FullResidueKernel.lean) gives the exact coordinate
quotient of two vectors that agree after full-width reduction.

[ResidueCoordinateModels](ResidueCoordinateModels.lean) characterizes
zero vectors by their entries at indices named by terms.

[ResidueContributions](ResidueContributions.lean) finds a term naming a
nonzero summand whenever a coordinate of the weighted sum is nonzero
at a point of a PRA model.

[Factor elements in the same fiber](TranslationTable.lean).
The table laws give an identity, closure,
cancellation on both sides and left division.
Use `Laws.kernel_factor` for any map
preserving multiplication and range.

[Evaluate a triple](TranslationBoxPrograms.lean).
The rules `pack_at` and `cover_at`
give the products with parentheses
fixed by the respective programs.

[Count a packing](TranslationPacking.lean).
Provide rows U(k) in the kernel of G
such that U(k)F(i) determines k.
If G sends every F(i) to the identity,
`Packing.bound` gives the box bound.

[Bound the table size from above](TranslationCover.lean).
Use `Covering.bound` when V(k)G(j)
covers the kernel of F, then apply
`Packing.le_cover` with G(F(i)) = e.

[Read the two conditions of the coset test](TranslationTest.lean).
Use `matches_iff` to obtain F(a) = e
and an index r below B with aG(r) = b.

[Read the coset equivalence laws](TranslationCosets.lean).
Use `Subgroup.refl` for the identity,
`Related.symm` for inverse translations
and `Related.trans` to compose translations.

[Read a coset label and its row](TranslationRepresentatives.lean).
Use `Subgroup.label_spec` at an input
with F(x) = e and `Subgroup.row_unique`
to compare two rows in the same coset.

[Get the cover from an endomorphism](TranslationImage.lean).
Use `Hom.image` for subgroup closure
and `Hom.covering` for a cover of
the identity fiber of any F.

[Check that each shift stays in its coset](TranslationShifts.lean).
Use `shifted_at` to read the two factors
and `Shifts.translate_related` after an
additional translation by F(u).

[Recover the pair of indices](TranslationShiftRecovery.lean).
Use `Shifts.recover` with two products
whose coset and shift indices are in range.
The arguments of F may differ.

[Use the index inequality](TranslationIndex.lean).
Apply `Shifts.packing` to construct the
rows, then `Shifts.index_bound` with
the additional condition G(F(i)) = e.

[Use either direction of the label criterion](TranslationLabelEquality.lean).
Apply `Subgroup.related_of_label` to
produce a translation and
`Subgroup.label_of_related` to deduce
equality of labels.

[Use a witness to certify the search result](TranslationPreimage.lean).
Theorem `preimage_spec` converts any
in-range solution of aF(i) = b into the
same guarantees for the computed index.

[Move between rows and translated products](TranslationExtension.lean).
Use `extension_row` to locate J(t)F(u)
and `extension_cases` to decompose
an arbitrary row in range.

[Rearrange products of table entries](TranslationProductExchange.lean).
Use `Group.left_comm` with three bounded
entries and `Group.exchange` with four.

[Use the laws for a power program](TranslationPowers.lean).
Apply `Powers.add` to split a sum of
indices and `Powers.in_kernel` to lift
the kernel test from g to every power.

[Reduce two indices below n](TranslationPowerReduction.lean).
Use `NormCycle.reduce` to obtain a new
index below n and a table element whose
image accounts for the removed power.

[Choose an exponent below n](TranslationPowerComplement.lean).
Use `NormCycle.complement` to find t
and u with J(i)J(t) = F(u), including
the case i = 0.

[Use both membership rules](TranslationPowerMembership.lean).
Apply `NormCycle.member` to a power
and `NormCycle.contains` to an image
value. Use `NormCycle.into_extension`
for the range of every listed element.

[Find the row of a product](TranslationExtensionProduct.lean).
Apply `NormCycle.product` to the two
row bounds to obtain an in-range row
and its product equation.

[Use the extension as a subgroup](TranslationExtensionSubgroup.lean).
Use `NormCycle.inverse` for the inverse
of an individual row and `NormCycle.subgroup`
for the complete list of subgroup laws.

[Reduce an equality to the exponent difference](TranslationPowerDifference.lean).
Apply `NormCycle.difference` for ordered
exponents and `NormCycle.separate` to
handle the two possible orders.

[Derive cancellation and division](TranslationMonoid.lean).
Use `group_of_inverse` with closure,
associativity, commutativity, a left identity
and an inverse for each entry.

[Use the change equation in a group table](TranslationChange.lean).
Apply `Group.change_hom` for multiplicativity
and `Group.change_fixed` to deduce that any
translation fixing one entry is trivial.

## Rational bases and determinant readings

[Encode the multiplication table of a rational basis](RationalBasisReading.lean).
The cell at `(i,j)` is the entire coordinate vector of the product of the two
basis elements. Reading this vector proves the multiplication law in every
embedding. [Compute a determinant](DeterminantReading.lean) and
[read determinants and their products](RationalDeterminantReading.lean)
in that same basis.

A [matrix action](KernelMatrix.lean) can be [iterated with changing widths](KernelPath.lean).
[Select a final row](Coordinates/KernelBranch.lean) and
[sum the responses over paths](Coordinates/KernelSums.lean).
The [two weighted sums](Coordinates/CoordinateSum.lean) have
[a rational realization](Coordinates/RationalCoordinateSum.lean),
[norm bounds](Coordinates/CoordinateBounds.lean) and a
[scaling rule](Coordinates/RationalGauge.lean).
A [rational block metric](Coordinates/RationalBlockMetric.lean)
[acts within each block](Coordinates/BlockMetricAction.lean) and
[gives a Kronecker pairing](Coordinates/BlockMetricPairing.lean).

## Packed determinants and symmetric powers

- [Packed minors](Packed/PackedMinor.lean) read columns of a matrix augmented by a scalar identity block. Compute the [selected determinant](Packed/SelectedDeterminant.lean), [search for a quotient](Packed/QuotientSearch.lean) and [recover a unit](Packed/ResidueUnitSearch.lean) from the multiplication tensor.
- [Quotient search](Pivot/PivotQuotient.lean) chooses the least accepted word. A zero target gives zero even after [negation](Pivot/NegativeWord.lean).
- [Pivot matrices](Pivot/PivotMatrix.lean) replace one identity column. The [determinant proof](Pivot/PivotUnitReading.lean) keeps the identity permutation and uses the recovered unit.
- [Read the matrix entry for one letter](SymmetricPower/CompiledLetter.lean) as a product indexed by the [homogeneous exponents](../../Combinatorics/Multinomial/ExponentReading.lean).
- [Symmetric powers](SymmetricPower/SymmetricPowerFromExponents.lean) use [histograms](SymmetricPower/AssignmentHistogram.lean) to count occurrences in a word and select the required monomial.

See the [module catalog](MODULES.md) for the derivations and their source packets.

## Monic quotients

[DivisionReduction](Monic/DivisionReduction.lean) reduces the relation and the long-division remainder together. [ProductReduction](Monic/ProductReduction.lean) applies the calculation to all coordinates of a packed product.

[Repack coefficients and project monic products](Monic/MonicWordAgreement.lean)
at a common working width. The relation and inputs may be specified
as words of their respective coefficient moduli.

[Identify the packed relation with the lifted coefficient word](Monic/MonicLiftAgreement.lean)
at any positive target modulus. For the selected word this gives the prescribed
monic relation at prime-power precision.

[Read the prescribed relation and its tensor](Monic/PrescribedMonicReading.lean)
at a root in a commutative algebra over the residue ring. For
`2 ≤ p ≤ q` with `p ∣ q`, [reduce a basis product](Monic/MonicTensorPrime.lean)
modulo `p` at the same packed address.

[PacketEquality](Monic/PacketEquality.lean) recovers a bounded word
from its digits. For any positive base it also gives equality of
normalized vectors from equality of their packed words.

[PacketUnit](Monic/PacketUnit.lean) reads the constant basis vector
from a unit certificate. Given this vector and the packet dimensions,
[MonicPresentation](Monic/MonicPresentation.lean) compares products
and powers across presentations of the same relation.

[MonicWordProjection](Monic/MonicWordProjection.lean) proves that packed multiplication commutes with reduction modulo (p, X^I) when the defining relation vanishes there.

[Build the multiplication tensor](Monic/MonicTensor.lean) from a monic relation.
The [unit test](Monic/MonicUnitReading.lean) accepts the constant polynomial one.
[Commutativity](Monic/MonicCommutative.lean), [associativity](Monic/MonicResidueRepack.lean)
and [scalar multiplication](Monic/ResidueScalar.lean) work for any packet
whose modulus and width agree provably with those used to build the tensor.
The proofs use [readback on bounded words](Monic/MonicResidueReadback.lean)
before reducing arbitrary vector entries.

[GeneratorRelation](Monic/GeneratorRelation.lean) prescribes a top power by negating the packed coefficient vector and decodes it after reduction.
[PowerBasis](Monic/PowerBasis.lean) gives the basis products and constant words.
[UnitDigits](Monic/UnitDigits.lean) identifies every certified unit with one.
[EvenVector](Monic/EvenVector.lean) projects the even coordinates and kills odd basis vectors.

## Exact evaluation

[BasisEmbedding](BasisEmbedding.lean) proves that the double sum for a
coordinate computes multiplication under any embedding satisfying the
basis identities. [Products](Products.lean), [WeightedSums](WeightedSums.lean)
and [RowAction](RowAction.lean) give the corresponding rules for finite
products, weighted sums and row actions in a commutative semiring.

## Residues

[ExactDivision](ExactDivision.lean) proves that scaling the exact
coordinate quotients recovers a normalized vector, including when
the divisor has no inverse modulo the coefficient modulus.

[ResidueProducts](ResidueProducts.lean) proves the coordinate laws
modulo a positive integer. [ResidueAlgebra](ResidueAlgebra.lean)
assembles the results into vectors and iterates multiplication.

- [Addition](ResidueAdd.lean), [weighted sums](ResidueSums.lean),
  [iterated sums](ResidueVectorSumFold.lean) and
  [coordinate lookup](ResidueVectorSumReading.lean) handle finite sums.
- A product with a [zero factor](ResidueZeroFold.lean) vanishes.
  [One exceptional factor](ResidueUnitFold.lean) determines a product
  whose other factors equal the specified identity vector.
  [Linearity](ResidueFoldLinearity.lean) applies at one factor.
- [Addition laws](ResidueAdditionLaws.lean) cover exact reassociation,
  normalization of products and comparison of weighted and iterated sums.
  [Scalar laws](ResidueScalarLaws.lean) give both distributive laws,
  scaling by a multiple of the modulus and the zero identities.
  [Projection](ResidueProjection.lean) reduces both dimension and modulus.
  [Basis expansion](ResidueBasis.lean) recovers the normalized input from
  the sum of its scaled radix powers.
- [ResidueDeterminant](ResidueDeterminant.lean) computes a signed
  permutation sum, proves row addition and reads its determinant.
- [Swapping adjacent rows](ResidueRowPair.lean) negates each determinant
  coordinate. The [sign of a sequence of swaps](ResidueRowSign.lean)
  depends on its parity. Since each [sign](../../AnalyticNumberTheory/ModularArithmetic/ResidueSigns.lean)
  acts as an involution, [moving a row](ResidueRowMovement.lean)
  preserves vanishing, including for even moduli. The
  [resulting layout](ResidueRowLayout.lean) preserves the order of
  the rows left behind.

[Iterate right multiplication](ResidueScalarIteration.lean) by a fixed
vector. The lengths add under composition, even for a nonassociative
table. At positive modulus the iterates preserve addition and scaling.

[Act by a signed pair](SignedResidueSum.lean) using `a + (M−1)b` for
`a−b` at modulus `M ≥ 1`. Equal differences give the same scaling,
so a sum of multiples of a fixed vector uses only the signed total.

[Sum a common vector on successful tests](ResidueFilteredSum.lean)
by multiplying it by the number of nonzero test results. A common
weight multiplies this count at any positive modulus.

[Exchange the two sums of a rectangular array](ResidueVectorFubini.lean)
using the four-term exchange for vector addition. Either index set
may be empty.

[Move a fixed right action and scalar](ResidueActionFold.lean)
through a finite sum of residue vectors at any positive modulus.

## Rational representatives

[ClearedCoordinates](ClearedCoordinates.lean) relates a rational vector
to the residues of a common multiple of its entries.
[RationalLinear](RationalLinear.lean) constructs the basis and zero vectors
and handles addition and scalar multiplication.
[RationalVectorSum](RationalVectorSum.lean) transports bounded sums of
rational vectors to residue vectors using a common clearing factor.
[RationalProducts](RationalProducts.lean) multiplies the two clearing
factors at fixed prime-power precision.
[RationalProductLinearity](RationalProductLinearity.lean) proves
bilinearity, right zero annihilation, scalar homogeneity, and finite
linear-combination intertwining for `rationalCoordinate` and `rationalProduct`.
[VectorValuationDescent](VectorValuationDescent.lean) proves `p`-adic
vector valuation lower bounds (`vectorAtLeast`), left-multiplication
preservation, one-power cancellation (`k ↦ k - 1`), linear-combination
descent, lossless integral dot factorization, and coordinatewise
half-precision (`2d -> d`) cleared congruences.
[RationalProductIntegral](RationalProductIntegral.lean) proves closure
of prime-integral vectors under these products.

[PrimitiveScalarReadback](PrimitiveScalarReadback.lean) proves that
a reduced rational is integral at `p` from a cleared comparison with
a vector having one coordinate prime to `p`. One digit beyond the
clearing loss suffices. [UnitScalarReadback](Packed/UnitScalarReadback.lean)
obtains that coordinate by applying the certified table unit to the
first basis vector.

[Read a binomial transform of rational vectors](RationalBinomialVector.lean)
in any coordinate below the dimension. Applying a fixed left
factor first gives a scalar transform of the product coordinates.

[The vector form of Pascal’s rule](RationalBinomialVectorShift.lean) transforms adjacent
sums at degree `m` to compute the original transform at degree `m+1`.

[Transform the products by a fixed left factor](CyclicBinomialProjection.lean).
The packed result equals the product of that factor with the
transformed vector.

[Vector addition](RationalVectorAddition.lean) is associative and commutative.
Scaling a vector by `−1` and adding it back gives the zero vector.

[Left multiplication preserves linear operations](RationalVectorDistributivity.lean) as
equalities of the packed vectors for every multiplication tensor.

[CyclicTensor](CyclicTensor.lean)
encodes multiplication modulo Xᵐ − 1 independently of the precision.
 [RationalBasisProduct](RationalBasisProduct.lean) reads one input
 coordinate when the corresponding slice of the tensor is a delta.
 [CyclicRotation](CyclicRotation.lean) gives the forward and inverse
 index formulas for multiplication by a power of X.
 [CyclicAction](CyclicAction.lean) proves invariance under simultaneous
 translation of the phase and the output coordinate.
 [CyclicConvolution](CyclicConvolution.lean) evaluates `rationalProduct (cyclicTensor m) m`
 as a single cyclic convolution sum, proves commutativity, clears arbitrary
 rational vectors via cofactor products without division, and defines the
 cyclic conjugation involution `cyclicConjugate`.

[Cyclic associativity](CyclicAssociativity.lean) follows by interchanging two
weighted sums. For `k,j < m` the coordinate `(k+j) mod m` after
rotating the right factor by `k` equals the original coordinate `j`.

[Form a binomial product](CyclicBinomialProduct.lean) from the entries `Fᵢ Gₘ₋ᵢ`.
Reversing the input and commuting each product exchanges `F` and `G`.

[Exchange the two families in a binomial product](CyclicBinomialExchange.lean)
while keeping the transform on the second factor. At each
coordinate `Pₘ(F,TG) = Pₘ(G,TF)`.

[An initial correction E](CyclicBinomialSeed.lean) contributes `GₘE` to the
degree `m` binomial product of `G` with the corrected family.

[Transform adjacent sums](CyclicBinomialAdjacent.lean) by increasing the degree
by one. This splits their binomial product into the original
product and a rotated term.

[The quadratic recurrence](CyclicBinomialRecurrence.lean) uses the shift law through
degree `m+1`. At the chosen coordinate the initial correction must
act as the identity only on `Fₘ` and `Fₘ₊₁`.

[Reduce a cyclic vector](CyclicReduction.lean) to its canonical packed code.
This operation agrees with adding zero and fixes all packed sums
and products.

[Take the quotient by provable equality after reduction](CyclicQuotient.lean).
The dimension may have free variables. On canonical representatives
`of_exact` recovers an iPRA derivation of code equality.

[The commutative ring structure](CyclicRing.lean) supports polynomial
calculations on quotient classes. Use `product_eq` for a derivation
about the packed products in the original context.

[Split a sum of natural scalars](CyclicNaturalScale.lean) even when both are
terms with free variables. Scaling by a numeral becomes ordinary
multiplication in the quotient.

[A degree-zero transform](CyclicBinomialZero.lean) returns the reduction of the
initial vector. The two represent the same element of the ring.

[Read a transform at numeral degree](CyclicBinomialNumeral.lean) using an ordinary
finite sum and the natural casts of its binomial coefficients.

[Read the binomial convolution](CyclicBinomialExpansion.lean) either one coordinate
at a time or as a sum of products in the ring at fixed degree.

[Dilate indices](CyclicDilation.lean) by reading coordinate `ui mod d` at
`i`. For `d ≥ 2` and a unit `u` modulo `d` this commutes with cyclic
multiplication.

[Scale any vector](CyclicScaleReduction.lean) and the resulting code is fixed
by reduction. No normalization hypothesis on either input is needed.

[Conjugating a basis vector](CyclicConjugation.lean) gives its multiplicative
inverse. For arbitrary codes, double conjugation gives the reduction.

[Dilations](CyclicRingDilation.lean) preserve addition and reduction for
all multipliers. At period `d ≥ 2` a unit also preserves the
multiplication and identity of the ring.

[The adjoint](CyclicRingConjugation.lean) is dilation by minus one on the quotient.
For periods at least two it preserves products and commutes with
unit dilations.

[Period-refinement embedding](CyclicPeriodEmbedding.lean) maps `[a mod M]`
to `[a·F mod (M·F)]` as a ring homomorphism `CyclicRing.embedHom` that
commutes with scaling, adjoints, unit dilations, and refinement composition.

[Read the dot product of W and Y](CyclicCorrelation.lean) at coefficient
zero of `W* Y`. Taking `Y = PᵤV` gives a residue correlation.

[Multiply two powers of the same vector](CyclicRingPowers.lean) by adding
their exponents. Both sides have identical packed codes, including
at exponent zero.

[Compare constant coefficients](CyclicCauchy.lean) of adjoint products
by Cauchy–Schwarz, allowing arbitrary rational codes in both vectors.

[Move a unit dilation or the adjoint across a power](CyclicPowerAdjoint.lean)
at period `d ≥ 2`. The adjoint of a power of a skew element carries
the factor `(−1)ᵏ` at exponent `k`.

[Bound one more multiplication](CyclicProductCap.lean) by maximizing the
product code over the current interval of left inputs and a fixed
interval of right inputs. The bound grows monotonically.

[Move a unit dilation across the constant coefficient](CyclicDualDilation.lean)
using its inverse on the other factor. At period `d ≥ 2` the
identity works for arbitrary packed inputs.

[Reassociate three factors at a chosen coordinate](CyclicRingCoordinates.lean).
The scalar codes agree exactly even if the packed factors have
unnormalized entries.

[Apply Cauchy–Schwarz at indices two apart](CyclicSkewMoments.lean) to
the sequence `Xₖ = R Jᵏ` at period `d ≥ 2`. For skew `J`,
the constant coefficients of `Xₖ* Xₖ` are log-convex.

[Use the identity `X² = 1`](CyclicPowerUnit.lean) to replace a sum of
exponents by their difference when the first is at least the second.

[Pair a weighted sum of inverse dilations](CyclicWeightedDilation.lean) with a cyclic
vector. A term of weight zero vanishes for any residue, including
a nonunit.

[Keep a common denominator](CyclicRepresentatives.lean) through entrywise additions,
negations and natural multiples. Scaling by a rational with its own
denominator multiplies the two denominators.

[Reindex a sum of unit dilations](CyclicUnitOrbit.lean) by multiplying
the index by a unit. At coordinate zero the count gives `φ(N)`.

[Multiply or dilate adjoint squares](CyclicPositiveSquares.lean) in the cyclic
ring. The nonnegativity of their constant coefficients holds
for any packed representative.

[Apply the adjoint square test](CyclicSquareBounds.lean) to `M+L` and `M−L`
to obtain `−M[0] ≤ L[0] ≤ M[0]` on the original codes.

[Identify the two endpoint dilations](CyclicDilationEndpoints.lean) in the quotient.
After multiplication, the identity and signed adjoint formulas give
equalities of packed codes.

[Scale a cyclic product with a zero coordinate](CyclicSignedCoordinate.lean).
The same coordinate vanishes after multiplying the first vector by
any internal power of a scalar multiple of the unit.

[Sum the weighted terms of a cyclic probe](CyclicWeightedTest.lean). When
the total majorant is less than four times the distinguished value,
the two contributions force positivity at a positive squared weight.

[ResidueProjectionScale](ResidueProjectionScale.lean) compares a row
modulo p with its multiple by t modulo tp. Scaling and cancellation work
coordinate by coordinate, including for a noninvertible multiplier.

[DigitAssemblyAndCarryCancellation](DigitAssemblyAndCarryCancellation.lean)
formalizes in embedded iPRA (zero `GRH/` imports) radix output decoding and
three-share lifted carries (`radixOutput`, `threeShareCarry`,
`threeShare_exact_lift`, `threeShareCarry_bound`), the aperture support height
and profile (`apertureSupportHeight`, `apertureProfile`), triangular
carry-perturbed digit reads (`triangular_digit_read_cleared`,
`triangular_digit_read_recip`, `triangular_digit_read_sqrt_recip`),
sharing-term cancellation (`sharing_cancellation_assembly`), the three-block
precision loss schedule (`three_block_interval_partition`,
`three_block_loss_sum`), and the abstract two-bounds contradiction
(`two_bounds_rh_contradiction`).

[PadSplitClockAndKeepElimination](PadSplitClockAndKeepElimination.lean)
formalizes in embedded iPRA (zero `GRH/` imports) pad-split dual reduction
(`padLowSignal` and its modulus/quotient/divisor/prime recoveries), the dyadic
band inclusions (`dyadic_band_lower_inclusion`, `dyadic_band_upper_inclusion`),
Keep/Correction slot counts (`keep_term_low_signal_count`,
`correction_term_pad_count`), program-comparison discrepancy bounds, the
angular-clock anchor-to-endpoint displacement and step-speed sandwich
(`clock_anchor_to_endpoint_lower`, `clock_slow_path_excluded`,
`clock_step_numerator_identity`, `clock_step_speed_lower`,
`clock_step_speed_upper`), and Keep-term side-piece exclusion with `tagStep`
cap saturation (`keep_low_piece_excluded`, `keep_high_piece_excluded`,
`tagStep_assoc_meet`, `tag_cap_saturated_of_designated`).

[CellQuotientAndPadDisplacement](CellQuotientAndPadDisplacement.lean)
formalizes in embedded iPRA (zero `GRH/` imports) the profile `join`/`meet`
algebra and local cell directness (`join`, `letter_profile_dominates_H0_off_sector`,
`cell_direct_sum_local_dominance`), pad profile dominance and pad displacement
vanishing (`pad_profile_dominates_everywhere`, `pad_convolution_small_step_bound`,
`pad_confinement_forces_open_cell`, `pad_displacement_contradiction`), free
correction on `s_+` (`end_cell_H0_dominates_s_plus`,
`beta_over_gamma_pow_integral_exponent`, `permutation_support_dominates_s_plus`),
and the short-interval prime-count lower bound
(`short_interval_prime_count_lower`).

[AngularDisplacementFactorization](AngularDisplacementFactorization.lean)
formalizes in embedded iPRA (zero `GRH/` imports) signed path displacement
telescoping (`signed_step_balance`, `signed_path_displacement_telescope`),
degree-weighted slope interval closure (`slope_interval_closed_mul`,
`slope_strict_below_closed`, `slope_above_closed`), squarefree polarized
monomials and nilpotent truncation (`squarefree_overlap_vanishes`,
`polarized_inverse_sign_parity`, `nilpotent_positive_degree_sum_ge`,
`nilpotent_series_vanishes_above_slots`), Atkinson three-interval splitting
(`atkinson_three_interval_trichotomy`, `atkinson_three_interval_disjoint`),
single-slot side absorption (`slot_below_absorbed_into_lower_factor`,
`slot_above_absorbed_into_upper_factor`), and fast-window pigeonhole slot
allocation (`bounded_window_sum_le_mul`, `fast_window_pigeonhole_contradiction`).

[LatticeSplitAndFanWalls](LatticeSplitAndFanWalls.lean)
formalizes in embedded iPRA (zero `GRH/` imports) exact two-share lattice
splits and convex-hull support inclusion–exclusion (`exact_lattice_split_partner`,
`two_share_box_alphabet_bound`, `join_comm`, `join_assoc`,
`support_join_inclusion_exclusion`), angular fan-wall off-sector support and
short-arc overlap (`fan_wall_off_sector_two_D0`, `fan_wall_off_sector_D0`,
`fan_wall_overlap_meet_eq`, `fan_wall_overlap_zero_outside_arc`,
`fan_wall_overlap_cap`), and high-seed momentum-slope weighted averages and
horizontal fraction bounds (`seed_slope_weighted_average_identity`,
`seed_horizontal_fraction_lower`, `seed_horizontal_fraction_upper`,
`seed_anchor_share_lower`).

[FilteredPowerGatesAndRetention](FilteredPowerGatesAndRetention.lean)
formalizes in embedded iPRA (zero `GRH/` imports) the two-products gate
identity (`two_products_add_identity`, `two_products_monus_identity`), the
input holding support `K_in` and gap-split support bounds
(`inputHoldingSupport`, `inputHoldingSupport_zero_on_sector`,
`inputHoldingSupport_ge_W0_above_sector`, `gap_up_support_lower`,
`gap_smaller_support_cap`), the uniform `2 χ` retention bin-variation bound and
high-seed `[1/(2q), 2/q]` verification (`retention_ratio_bin_variation`,
`high_seed_last_stage_lower`, `high_seed_last_stage_upper`), and low-digit
scaled output integrality, free lower-degree factor witness, residue recovery,
and stage log-width growth (`low_digit_multiplier_exponent`,
`low_digit_lower_degree_factor_witness`, `low_digit_residue_recovers_A`,
`stage_log_width_growth`).

[`FilteredPowerProbeDepthAndTangentLocalization`](FilteredPowerProbeDepthAndTangentLocalization.lean)
formalizes OpenAI ERH §16 (`A lower bound for the increment from the filtered power`,
eqs. `t:jointprobe`, `t:jointcone`, `t:chordgap`, `t:star`, `t:rem`, Claim `t:loc`,
and `t:retained-local`) in 18 embedded-iPRA theorems with zero `GRH/` imports:
convex secant bounds and joint cone saturation (`convex_secant_lower_bound`,
`read_truncation_monus_eq_meet`, `joint_cone_coordinate_lower`,
`cone_truncation_arc_removal`), quadratic chord gap and tilted affine graded ideal
closure (`quadratic_chord_gap_lower`, `affine_lower_part_additive`,
`tilt_loss_additive`, `tilt_loss_region_cap`, `graded_ideal_convolution_D`,
`graded_ideal_convolution_N`, `shallow_product_forces_shallow_factors`,
`two_expression_join_in_ideal`), and starred/remainder local representatives with
filtered multiplication weight tolerance (`star_rem_split_meet_eq`,
`rem_profile_inner_window_lower`, `shallow_star_confines_to_window`,
`first_weight_cross_diff_identity`, `four_pred_le_sq`,
`filtered_mul_weight_within_tolerance`).

[`ControlledPermutationReflectionAndTwist`](ControlledPermutationReflectionAndTwist.lean)
formalizes OpenAI ERH §14 (`Reflection by a controlled permutation`, Lemmas `t:capacity`,
`t:twist`, `t:wire`, `t:unfold`, Corollary `t:reflected`, Theorem `t:mirrorbound`,
and eq. `t:cross`) in 17 embedded-iPRA theorems with zero `GRH/` imports: controlled
vectors and CAT(0) squared-distance bounds (`controlled_vector_normalized_lower`,
`cat0_squared_distance_lower`, `capacity_free_extension_sandwiched`), permutation
twist superadditivity and tensor subadditivity (`reveal_sum_lower_bound`,
`twist_single_page_exact`, `twist_list_concat_le_full`, `twist_superadditive`,
`twist_tensor_subadditive`), wire-block dimension growth and exact value
(`wire_block_dimension_ge_succ`, `wire_block_dimension_growth`,
`wire_type_count_step`, `wire_normalized_value_exact`), and two-page unfolding,
reflected half-perimeter splitting, and mirror cross-submodularity
(`unfold_distance_gap_vanishes`, `reflected_diagonal_half_perimeter_identity`,
`example_triangle_mirror_increment`, `mirror_cross_submodularity_lower`,
`mirror_integrand_strip_identity`).

[`SensorExtractionAndDigitIncrement`](SensorExtractionAndDigitIncrement.lean)
formalizes OpenAI ERH §§11–12 (`From prime excess to exact copies` and
`Multiplicity and the contribution of one digit`, eqs. `r:catalystlower`, `t:birth`,
`a:digitprecision`, `a:F`, Definition `a:full`) in 16 embedded-iPRA theorems with
zero `GRH/` imports: Frobenius scaling, split-prime box injectivity, and catalyst
lower bounds (`frobenius_scale_cross_identity`, `frobenius_scale_closeness_transfer`,
`box_norm_injectivity_mod_prime`, `catalyst_pressure_lower_from_wire`), Bini
shared-index interpolation and three-clause reads
(`catalyst_three_clause_linear_identity`, `three_clause_read_min_lower`,
`enlarged_box_contains_translate`, `bini_amortized_extraction_increment`), `H`/`J`
birth increment errors and order-swap bounds
(`independent_diagonal_zero_increment_error`, `stage_increment_interval_diff_le_err`,
`two_stage_increment_errors_add`, `read_order_swap_increment_sandwich`), and digit
carry balance, balanced `τ = R^{-1/2}` loss, and aperture profile bounds
(`three_share_digit_sum_balance`, `balanced_precision_loss_sum`,
`aperture_taper_profile_bounds`, `full_digit_initial_HJ_accumulation`).

[`SymmetricAlgebraPressureAndTagProbes`](SymmetricAlgebraPressureAndTagProbes.lean)
formalizes OpenAI ERH §§7–9 (`Pressure and masks for symmetric algebras`,
`Radial probes for finite tensors`, and `Frobenius and the pressure of a product`,
eqs. `r:hinge`, `r:rescale`, `r:masks`, `t:probe-increment`, `t:completion`,
`r:twotag`, `r:localineq`, `r:exchange`, `r:test`, `r:separatephases`, `r:pairrows`)
in 16 embedded-iPRA theorems with zero `GRH/` imports: Bose measure rescaling and
mask decomposition (`hinge_gain_scale_identity`, `radial_measure_projection_bound`,
`mask_decomposition_min_bounds`, `mask_alternative_join_bounds`), radial probes and
depth-to-increment rules (`probe_product_depth_subadditive`,
`probe_frobenius_power_depth_scale`, `probe_split_min_le_of_either`,
`probe_increment_bound_telescoping`, `probe_completion_destination_bound`), and tag
certificates, Frobenius local inequality, and phase separation
(`twotag_profile_lower_and_cases`, `tag_degree_marker_charge_identity`,
`tag_marker_lowered_score_restore`, `tag_exchange_degree_bound`,
`tag_phase_test_margin_sum`, `separate_phases_algebraic_identity`,
`paired_rows_intercept_strict_order`).

[`FiniteValueReadsAndKnowledgeRules`](FiniteValueReadsAndKnowledgeRules.lean)
formalizes OpenAI ERH §6 (`Reading a finite value`, Lemmas `t:reveal` and
`t:marginal`, eq. `t:baseline`, Theorem `t:read`, Corollary `t:diagonalread`,
and Theorem `t:knowledge`) in 16 embedded-iPRA theorems with zero `GRH/` imports:
convex-hull and reveal bounds (`reveal_convex_hull_zero_increment`,
`reveal_label_upper_bound`, `reveal_two_step_subadditive`), additive-sharing
baseline and independent diagonal reads (`read_baseline_identity`,
`read_available_decomposition_zero`, `read_zero_profile_free`,
`read_profile_monotone_gap`, `read_joint_two_scale_convexity`,
`diagonal_read_exact_increment`, `diagonal_read_fresh_origin_exact`,
`diagonal_read_covered_zero`), and marginal and knowledge rules
(`marginal_increment_free_bound`, `knowledge_sum_rule_meet`,
`knowledge_alt_rule_join`, `knowledge_monotone_decrease`,
`knowledge_order_swap_free`).

[`PlacedTensorAdelicComparisonAndExcess`](PlacedTensorAdelicComparisonAndExcess.lean)
formalizes OpenAI ERH §§4–5 (`Tensor functionals and the product formula` and
`Two bounds for the excess per output`, eqs. `r:legmove`, `r:fold`, `r:pupper`,
`r:PF`, `r:exteriorlevel`, `r:normalized`, Lemma `r:jointplacement`, and Theorems
`r:bound` / `r:construction`) in 16 embedded-iPRA theorems with zero `GRH/` imports:
movement and folding bounds (`fold_sum_bound`, `leg_movement_two_step_triangle`,
`leg_movement_symmetry`, `direct_sum_diagonal_value_add`), adelic comparison and
product-formula saving (`adelic_gap_nonneg`, `adelic_product_formula_saving_bound`,
`adelic_single_prime_scalar_exact`, `adelic_finite_place_reduction_bound`),
exterior-algebra midpoint convexity (`exterior_binom_ratio_plus`,
`exterior_binom_ratio_minus`, `exterior_midpoint_sum_bound`,
`exterior_wire_cancellation`), and excess per output and main contradiction
(`excess_le_final_minus_low`, `main_theorem_scale_budget`,
`main_theorem_excess_contradiction`, `main_theorem_rh_from_excess_bounds`).

[`SpectralCutsAndTransferAlgebra`](SpectralCutsAndTransferAlgebra.lean)
formalizes OpenAI ERH §10 (`From spectral cuts to finite certificates`,
Theorem `r:interface`, Lemma `r:cutmask`, and eq. `r:productfailure`) in 17
embedded-iPRA theorems plus `tagAdd` with zero `GRH/` imports: virtual program
budgets (`virtual_program_integral_subadditive`,
`finite_subcover_join_exceeds_gap`, `constant_lowered_profile_convolution_id`),
failure-set quotient algebra (`failure_set_nested_in_tag`,
`failure_set_sum_union`, `failure_set_ideal_quotient_invariance`,
`failure_set_ideal_closed_under_mul`), affine cut splits and triangle density
bounds (`cut_clause_central_negative_at_origin`,
`cut_summand_read_exceeds_gap_outside_cell`, `cut_mask_excess_le_triangle_sum`,
`cut_support_lower_bounds_abs_x`, `cut_triangle_area_density_bound`,
`cut_triangle_area_identity`), and product-rule tag failure
(`tagAdd_comm`, `tagAdd_le_cap`, `product_failure_pigeonhole`,
`cut_displacement_momentum_pinning`).

[`ExcessPerLaneMasterSynthesis`](ExcessPerLaneMasterSynthesis.lean) chains all
OpenAI ERH §§4–20 & Appendix A components across Waves 12–20 into 12 end-to-end
embedded-iPRA pipeline theorems with zero `GRH/` imports: arithmetic upper-bound
assembly (`arithmetic_probe_to_catalyst_chain`, `arithmetic_bini_to_excess_upper`,
`spectral_cut_transfer_to_tag_margin`, `arithmetic_upper_bound_assembled`),
geometric construction lower-bound assembly (`geometric_mirror_and_twist_chain`,
`geometric_filtered_power_cone_chain`, `geometric_digit_birth_and_aperture_chain`,
`geometric_lower_bound_assembled`), and master contradiction synthesis
(`excess_pipeline_scale_and_variance`, `diagonal_read_and_knowledge_closure`,
`master_erh_contradiction`, `master_erh_target_of_excess_gap`).

[`FinitaryCommonScaleAndCutSchedule`](FinitaryCommonScaleAndCutSchedule.lean) replaces
non-constructive limit/ultrafilter choices in `RH-PRIME-BANDS.md` items 2–3 and OpenAI
ERH §§5.4 & 10.2 with explicit primitive-recursive schedules inside `Prf PRAAx` (zero
`GRH/` imports): effective cut-slope selection (`cutSlope`, `cutSlope_pos`,
`cutSlope_clears_budget`, `cutSlope_enforces_central_origin`), finite pigeonhole
witness extraction (`sum_fail_two_witness`, `sum_fail_four_witness`,
`scaled_error_sum_budget`, `finite_cut_displacement_vanishes`), and explicit
common-scale parameter schedule plugged into `master_erh_contradiction`
(`biniBatchSize`, `lowDigitPrecision`, `bini_batch_absorbs_m`,
`common_scale_exponent_room`, `effective_common_scale_budget`,
`finitary_erh_contradiction`).

[`CyclicVectorAlgebra`](CyclicVectorAlgebra.lean) provides the general cyclic-ring
vector-sum and iterated-product algebra over `CyclicRing`, `RationalVectorSum`,
`CyclicPeriodEmbedding`, `CyclicRingConjugation`, `CyclicRingDilation`, and
`RationalFiniteFubini` / `RationalPermutationSum` (zero `GRH/` imports; default
`maxHeartbeats`): conditional `itePos` and `le one d` conjugation/dilation laws;
coordinate readout, extensionality, congruence, split, scaling, left/right product
distributivity, Fubini interchange, permutation reindexing, filtered bijection
transport, grid product, and operator commutation for `rationalVectorSum`; and
`cyclicVecProd` laws including `split_at`, `mul_distrib`, `extract_factor`,
`row_collapse`, `natScale_basis`, `conjugate`, `dilate`, `mul_eigen`, and
`reindex_perm`.
