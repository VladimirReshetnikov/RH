import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinCellNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedEnvelope
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianScalarOrderCut
import IPRADerivations.Core.BinderTactics

/-! A paid Mellin sampling clock lets the actual critical-line cell use
the original detector row as a norm majorant with an additive (2/H). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinMajorant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open ComplexLogarithmRemainder (normSq)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (powerData powerF)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive nonnegative_of_representation)
open GaussianRationalMetric (bounded qnormSq comparison_of_cleared)
open GaussianRationalHorner (positive_product scalar_congr qmul)
open GaussianRationalSyntheticBounds (add_monotone)
open GaussianRationalSumMajorant (majorized from_representation)
open GaussianScalarOrderCut (bound_from_normLE scalar_nonnegative scalar_square)
open RationalArgmin (rationalLE)
open RationalArithmetic (add represents)
open RationalSquareRootBounds (square fraction_square)
open TwistThetaLeftMellinPowerNorm (halfReal)
open TwistThetaMarkedEnvelope (lower upper)
open TwistThetaWeightedNormVariation (weightedNorm scalar_le_of_square_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
  have right : Γ ⊢[PRAAx] represents (square (add (fraction R S) (fraction two H))) (ZT.ofNat (M*M)) (T*T) := by
    have rep := padded_representation R S H hS hH
    apply scalar_congr (.eqRefl _) ?_ (.eqRefl _)
      (RationalRepresentations.represents_multiply _ _ _ _ _ _ rep rep)
    apply ZT.derive
    simp only [M, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  have first : Γ ⊢[PRAAx] le (succ R*H) (R*H+S) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left (R*H) hHS)
  have sq := add_le_add_right (S*S) (le_mul_mono first first)
  have expand : Γ ⊢[PRAAx] le ((R*H+S)*(R*H+S)+S*S) (M*M) := by
    ipra_le! using [M]
  exact comparison_of_cleared _ _ _ _ _ _ hTT hTT left right
    (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right (T*T) (le_trans sq expand)))

private theorem padded_square_upper (v a b H : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rationalLE (add (weightedNorm v b a) (fraction one (H*H)))
      (square (add (lower v b a H) (fraction two H))) := by
  let w := weightedNorm v b a
  let r := upper v b a H
  let U := rawDen v
  let G := a*(U*U)
  let R := RationalSquareRootBounds.root (b*normSq (rawGaussian v)) G H
  let S := RationalSquareRootBounds.denominator G H
  have hU : Γ ⊢[PRAAx] le one U := raw_den_positive v
  have hG : Γ ⊢[PRAAx] le one G := by ipra_pos with [ha, hU] using [G]
  have hS := positive_product G H hG hH
  have hHS : Γ ⊢[PRAAx] le H S := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right H hG)
  have strict : Γ ⊢[PRAAx] neg (rationalLE (square r) w) :=
    (TwistThetaMarkedEnvelope.bracket v b a H ha hH).andE₂.andE₂.andE₁
  have genuine : Γ ⊢[PRAAx] rationalLE w (square r) := by
    ipra_cases RationalArgmin.total w (square r) as [bound, impossible] with [strict]
    · exact bound
    · exact .botE _ (strict.impE impossible)
  have lifted := add_monotone _ _ _ _ genuine (RationalArgmin.reflexive (fraction one (H*H)))
  exact RationalArgmin.transitive lifted (square_margin R S H hS hH hHS)

/-- Convert a paid squared-norm excess into the literal detector majorant.
The lower-root readback and its two dyadic units are uniform in the input. -/
theorem majorized_of_squared_bound (q v a b H : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] rationalLE (qnormSq q) (add (weightedNorm v b a) (fraction one (H*H)))) :
    Γ ⊢[PRAAx] majorized q (add (lower v b a H) (fraction two H)) := by
  let U := rawDen v
  let G := a*(U*U)
  let R := RationalSquareRootBounds.root (b*normSq (rawGaussian v)) G H
  let S := RationalSquareRootBounds.denominator G H
  let majorant := add (lower v b a H) (fraction two H)
  have hU : Γ ⊢[PRAAx] le one U := raw_den_positive v
  have hG : Γ ⊢[PRAAx] le one G := by ipra_pos with [ha, hU] using [G]
  have hS := positive_product G H hG hH
  have sq := RationalArgmin.transitive paid (padded_square_upper v a b H ha hH)
  have rep : Γ ⊢[PRAAx] represents majorant (ZT.ofNat (R*H+two*S)) (S*H) :=
    padded_representation R S H hS hH
  have hDen := positive_product S H hS hH
  have bounded := bound_from_normLE _ _ _ _ hDen rep (.andI (scalar_nonnegative _ _ _ hDen rep) sq)
  exact from_representation _ _ _ _ hDen (nonnegative_of_representation _ _ _ hDen rep) rep bounded

/-- The same detector rounding budget bounds any scalar whose square
is below the weighted squared norm plus one squared rounding unit. -/
theorem scalar_le_of_squared_bound (r v a b H : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] rationalLE (square r) (add (weightedNorm v b a) (fraction one (H*H)))) :
    Γ ⊢[PRAAx] rationalLE r (add (lower v b a H) (fraction two H)) := by
  let U := rawDen v
  let G := a*(U*U)
  let R := RationalSquareRootBounds.root (b*normSq (rawGaussian v)) G H
  let S := RationalSquareRootBounds.denominator G H
  let M := R*H+two*S
  let D := S*H
  let majorant := add (lower v b a H) (fraction two H)
  have hU : Γ ⊢[PRAAx] le one U := raw_den_positive v
  have hG : Γ ⊢[PRAAx] le one G := by ipra_pos with [ha, hU] using [G]
  have hS := positive_product G H hG hH
  have hD : Γ ⊢[PRAAx] le one D := positive_product S H hS hH
  have rep : Γ ⊢[PRAAx] represents majorant (ZT.ofNat M) D := padded_representation R S H hS hH
  have sq := RationalArgmin.transitive paid (padded_square_upper v a b H ha hH)
  have root := scalar_le_of_square_bound r M D hD
    (RationalArgmin.rationalLE_congr (.eqRefl _) (scalar_square majorant M D hD rep) sq)
  have read := comparison_of_cleared (fraction M D) majorant M M D D hD hD
    (fraction_represents M D hD) rep (le_congr (mul_comm _ _) (.eqRefl _) (le_refl (M*D)))
  exact RationalArgmin.transitive root read

/-- The clock condition pays the squared-norm error with (1/H)^2.
The remaining (1/H) is the detector's own square-root rounding width. -/
theorem original_cell_majorized (v p z B a b A D H : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (half : Γ ⊢[PRAAx] halfReal z B)
    (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D)
    (hH : Γ ⊢[PRAAx] le one H)
    (paid : Γ ⊢[PRAAx] le (two*(A*A)*(H*H)) ((D*D)*unit p)) :
    let x := powerData z B a b
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] majorized (qmul u v) (add (lower v b a H) (fraction two H)) := by
  intro x u
  have errorDen := positive_product _ _ (positive_product D D hD hD) (unit_positive p)
  have hHH := positive_product H H hH hH
  have error := GaussianEuclideanDistanceName.fraction_order _ _ _ _ errorDen hHH
    (le_congr (mul_comm _ _) (one_mul _).eqSymm paid)
  have old := TwistThetaLeftMellinCellNorm.original_cell_squared_bound v p z B a b A D hs half hD cap
  exact majorized_of_squared_bound (qmul u v) v a b H hs.andE₂.andE₁ hH
    (RationalArgmin.transitive old (add_monotone _ _ _ _ (RationalArgmin.reflexive _) error))

#print axioms majorized_of_squared_bound
#print axioms scalar_le_of_squared_bound
#print axioms original_cell_majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinMajorant
