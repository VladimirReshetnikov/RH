import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedEnvelope
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower

/-! A squared lower bound on the literal weighted theta norm gives a
lower bound on its computed envelope sample with one explicit error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMarkedEnvelopeOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (raw_den_positive nonnegative_of_representation square_monotone)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_associative add_commutative add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply negative)
open RationalHalfNinthProductLower (add_negative_cancel)
open RationalNormalForm (normalize_well_formed wellFormed)
open RationalSquareRootBounds (square upper_represents denominator_positive)
open TwistThetaMarkedEnvelope (lowerBody sampleData row_bracket upperAt)
open TwistThetaMarkedFirstMoment (primeNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem upper_nonnegative (A B H : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le one H) :
    let u := RationalSquareRootBounds.upper A B H
    Γ ⊢[PRAAx] sign u ⋏ wellFormed u := by
  intro u
  have hD := denominator_positive B H hB hH
  exact .andI (nonnegative_of_representation _ _ _ hD (upper_represents A B H hB hH))
    (normalize_well_formed _ _ hD)

/-- Any rational lower witness whose square is bounded by the actual
weighted theta norm lies at most (1/H) above its computed lower row. -/
theorem lower_sample_error (f : PTm 2) (N U V i x H r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (witness : Γ ⊢[PRAAx] rationalLE (square r) (multiply (fraction U V) (primeNorm f N i x))) :
    Γ ⊢[PRAAx] rationalLE r (add (inst2 (lowerBody f) i (sampleData N U V x H)) (fraction one H)) := by
  let l := inst2 (lowerBody f) i (sampleData N U V x H)
  let u := upperAt f N U V i x H
  have read := row_bracket f N U V i x H hV hH
  have upperInfo : Γ ⊢[PRAAx] sign u ⋏ wellFormed u := by
    exact upper_nonnegative _ _ H
      (positive_product _ _ hV (positive_product _ _ (raw_den_positive _) (raw_den_positive _))) hH
  have below : Γ ⊢[PRAAx] rationalLE r u := by
    ipra_cases (RationalArgmin.total r u) as [below, above] with [read, upperInfo, witness]
    · exact below
    · have impossible := transitive (square_monotone _ _ upperInfo.andE₁ above) witness
      exact .botE _ (read.andE₂.andE₂.andE₁.impE impossible)
  have paid := add_monotone l l _ _ (reflexive l) read.andE₂.andE₂.andE₂
  have cancel := (add_associative l u (negative l)).eqSymm.eqTrans
    ((add_congr (add_commutative l u) (.eqRefl _)).eqTrans (add_negative_cancel u l upperInfo.andE₂))
  exact transitive below (rationalLE_congr cancel (.eqRefl _) paid)

#print axioms lower_sample_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMarkedEnvelopeOrder
