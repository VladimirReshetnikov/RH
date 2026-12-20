import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormVariation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalSumMajorant
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianScalarOrderCut
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalPhaseCertificate
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.RationalSquareRootBounds
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalConvexSecants
import IPRADerivations.Core.LogicTactics

/-! Rational lower and upper bounds for the square root of a weighted
squared norm. A single padded lower endpoint bounds Gaussian rationals
and signed scalars from the same inequality on squares. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianWeightedNormRoots

open_ipra
open ComplexLogarithmRemainder (normSq)
open GaussianEuclideanDistanceName (fraction fraction_represents fraction_order)
open GaussianRationalHorner (positive_product scalar_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents nonnegative_of_representation)
open GaussianRationalMetric (qnormSq)
open GaussianRationalPhaseCertificate (square_represents)
open GaussianRationalSumMajorant (majorized from_representation)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianScalarOrderCut (bound_from_normLE scalar_nonnegative)
open GaussianWeightedNormVariation (weightedNorm)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add negative represents)
open RationalConvexSecants (nonnegative compare_same_from_natural)
open RationalSquareRootBounds (square fraction_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rawNumerator (z U : PTm n) : PTm n :=
  U*normSq (rawGaussian z)

private def rawDenominator (z V : PTm n) : PTm n :=
  V*(rawDen z*rawDen z)

def lower (z U V H : PTm n) : PTm n :=
  RationalSquareRootBounds.lower (rawNumerator z U) (rawDenominator z V) H

def upper (z U V H : PTm n) : PTm n :=
  RationalSquareRootBounds.upper (rawNumerator z U) (rawDenominator z V) H

ipra_subst rawNumerator [ComplexLogarithmRemainder.subst_normSq, GaussianRationalL1.subst_rawGaussian]
ipra_subst rawDenominator [GaussianRationalL1.subst_rawDen]
ipra_subst lower [RationalSquareRootBounds.subst_lower]
ipra_subst upper [RationalSquareRootBounds.subst_upper]

private theorem weighted_square_at (v U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] weightedNorm v U V ≐
      fraction (rawNumerator v U) (rawDenominator v V) := by
  have hE := raw_den_positive (Γ := Γ) v
  have hB : Γ ⊢[PRAAx] le one (rawDenominator v V) := by ipra_pos with [hV, hE] using [rawDenominator]
  have rep := GaussianRationalNormClearing.fraction_weight_represents v U V _ _ hV hE (raw_represents v)
  exact RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hB) rep (fraction_represents _ _ hB) hB hB (ZT.derive rfl)

/-- The lower endpoint is nonnegative. Its square is at most the weighted
squared norm, the upper endpoint's square is strictly larger, and the
two endpoints differ by at most `1/H`. -/
theorem bracket (v U V H : PTm n) (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H) :
    let w := weightedNorm v U V
    let l := lower v U V H
    let u := upper v U V H
    Γ ⊢[PRAAx] nonnegative l ⋏ (rationalLE (square l) w ⋏
      (neg (rationalLE (square u) w) ⋏ rationalLE (add u (negative l)) (fraction one H))) := by
  intro w l u
  let A := rawNumerator v U
  let B := rawDenominator v V
  have hE := raw_den_positive (Γ := Γ) v
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos with [hV, hE] using [B, rawDenominator]
  have den := RationalSquareRootBounds.denominator_positive B H hB hH
  have read := weighted_square_at v U V hV
  have low := scalar_nonnegative _ _ _ den (RationalSquareRootBounds.lower_represents A B H hB hH)
  have squareLow := rationalLE_congr (.eqRefl _) read.eqSymm
    (RationalSquareRootBounds.lower_square_bound A B H hB hH)
  have squareHigh : Γ ⊢[PRAAx] neg (rationalLE (square u) w) := by
    ipra_enter [small] with [read, hB, hH]
    exact (RationalSquareRootBounds.upper_square_strict A B H hB hH).impE
      (rationalLE_congr (.eqRefl _) read small)
  have width := RationalSquareRootBounds.bracket_width A B H hB hH
  have slack := fraction_order one (RationalSquareRootBounds.denominator B H) one H den hH
    (by ipra_le! with [hB] using [RationalSquareRootBounds.denominator])
  exact .andI low (.andI squareLow (.andI squareHigh (rationalLE_congr width.eqSymm (.eqRefl _) slack)))

private theorem padded_representation (R S H : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] represents (add (fraction R S) (fraction two H)) (ZT.ofNat (R*H+two*S)) (S*H) := by
  apply scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (RationalRepresentations.represents_add _ _ _ _ _ _ (fraction_represents R S hS) (fraction_represents two H hH))
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul]

private theorem square_margin (R S H : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le one H) (hHS : Γ ⊢[PRAAx] le H S) :
    Γ ⊢[PRAAx] rationalLE (add (square (fraction (succ R) S)) (fraction one (H*H)))
      (square (add (fraction R S) (fraction two H))) := by
  let M := R*H+two*S
  let T := S*H
  let P := (succ R*H)*(succ R*H)+S*S
  have hT := positive_product S H hS hH
  have hTT := positive_product T T hT hT
  have hSS := positive_product S S hS hS
  have hHH := positive_product H H hH hH
  have left : Γ ⊢[PRAAx] represents (add (square (fraction (succ R) S)) (fraction one (H*H))) (ZT.ofNat P) (T*T) := by
    have rep := RationalRepresentations.represents_add _ _ _ _ _ _
      (fraction_represents (succ R*succ R) (S*S) hSS) (fraction_represents one (H*H) hHH)
    have read := RationalAlgebra.add_congr (fraction_square (succ R) S hS) (.eqRefl (fraction one (H*H)))
    apply scalar_congr read.eqSymm ?_ (by dsimp only [T]; ipra_ring) rep
    apply ZT.derive
    simp only [P, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul]
    ipra_simps
    ring
  have right := square_represents _ _ _ (padded_representation R S H hS hH)
  have first : Γ ⊢[PRAAx] le (succ R*H) (R*H+S) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left (R*H) hHS)
  have sq := add_le_add_right (S*S) (Common.mul_le_mul first first)
  have expand : Γ ⊢[PRAAx] le ((R*H+S)*(R*H+S)+S*S) (M*M) := by
    ipra_le! using [M]
  exact compare_same_from_natural _ _ _ _ _ hTT left right (le_trans sq expand)

private theorem padded_square_upper (v a b H : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hH : Γ ⊢[PRAAx] le one H) :
    let G := rawDenominator v a
    let R := RationalSquareRootBounds.root (rawNumerator v b) G H
    let S := RationalSquareRootBounds.denominator G H
    let y := add (lower v b a H) (fraction two H)
    Γ ⊢[PRAAx] le one (S*H) ⋏ (represents y (ZT.ofNat (R*H+two*S)) (S*H) ⋏
      rationalLE (add (weightedNorm v b a) (fraction one (H*H))) (square y)) := by
  intro G R S y
  let w := weightedNorm v b a
  let r := upper v b a H
  have hU := raw_den_positive (Γ := Γ) v
  have hG : Γ ⊢[PRAAx] le one G := by ipra_pos with [ha, hU] using [G, rawDenominator]
  have hS := positive_product G H hG hH
  have hHS : Γ ⊢[PRAAx] le H S := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right H hG)
  have strict : Γ ⊢[PRAAx] neg (rationalLE (square r) w) :=
    (bracket v b a H ha hH).andE₂.andE₂.andE₁
  have genuine : Γ ⊢[PRAAx] rationalLE w (square r) := by
    ipra_rcases RationalArgmin.total (Γ := Γ) w (square r) as bound | impossible with [strict]
    · exact bound
    · exact .botE _ (strict.impE impossible)
  have lifted := add_monotone _ _ _ _ genuine (RationalArgmin.reflexive (fraction one (H*H)))
  exact .andI (positive_product S H hS hH) (.andI (padded_representation R S H hS hH)
    (RationalArgmin.transitive lifted (square_margin R S H hS hH hHS)))

/-- A squared norm within `1/H²` of the weighted bound admits the
computed lower endpoint plus `2/H` as a majorant. -/
theorem majorized_of_squared_bound (q v a b H : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] rationalLE (qnormSq q) (add (weightedNorm v b a) (fraction one (H*H)))) :
    Γ ⊢[PRAAx] majorized q (add (lower v b a H) (fraction two H)) := by
  ipra_rcases (padded_square_upper v a b H ha hH) as ⟨den, rep, upperSq⟩
  have bounded := bound_from_normLE q _ _ _ den rep
    (.andI (scalar_nonnegative _ _ _ den rep) (RationalArgmin.transitive paid upperSq))
  exact from_representation q _ _ _ den (nonnegative_of_representation _ _ _ den rep) rep bounded

/-- The same allowance bounds a scalar of either sign. -/
theorem scalar_le_of_squared_bound (r v a b H : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] rationalLE (square r) (add (weightedNorm v b a) (fraction one (H*H)))) :
    Γ ⊢[PRAAx] rationalLE r (add (lower v b a H) (fraction two H)) := by
  ipra_rcases (padded_square_upper v a b H ha hH) as ⟨den, rep, upperSq⟩
  exact RationalArgmin.transitive (GaussianRationalL1.le_abs r)
    (GaussianRationalL1.abs_le_of_square_bound den rep (square_represents _ _ _ rep)
      (RationalArgmin.transitive paid upperSq))

#print axioms bracket
#print axioms majorized_of_squared_bound
#print axioms scalar_le_of_squared_bound

end LeanProofs.IPRA.Analysis.GaussianWeightedNormRoots
