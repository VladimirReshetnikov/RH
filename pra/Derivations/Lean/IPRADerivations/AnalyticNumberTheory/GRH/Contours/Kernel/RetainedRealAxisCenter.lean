import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.GeneratedRealRawPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameReciprocal
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! The signed reciprocal margin reaches the genuine real-axis Taylor
observation for every retained character whose square is principal. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRealAxisCenter

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedFullReportEvaluatorAgreement (rawData subst_rawData)
open RetainedTaylorEvaluationName (nameF)
open QuadraticRightBoxGrid (centeredVertex)
open GeneratedExponentTables (count)
open GeneratedRealCharacterDigits (squarePrincipal)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterHalfTurnReadback (halfTurnClock)
open RawExponentTableProgram (totientT)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_diagonal_at)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open RawCharacterPrunedSampling (shortCutoff shortPrefix inputPrecision stridedComparisonCost strided_name_against_prefix)
open ComplexQuarticDyadicTail (dyadic)
open GeneratedRealCharacterMargin (exactValue exact_value_lower_of_count)
open GeneratedRealCharacterTable (modulus_two_le)
open GeneratedRealRawPrefix (prefix_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def centerData (q o J : PTm n) : PTm n :=
  RetainedTaylorEvaluationName.data q o J (centeredVertex J one zero one zero)

private theorem raw_data_at_one (q o : PTm n) :
    Γ ⊢[PRAAx] rawData q o one one zero (one*zero) one zero ≐ rawData q o one one zero zero one zero := by
  ipra_congr (rawData (var 0) (var 1) one one zero (var 2) one zero : PTm 3)
    with [.eqRefl q,.eqRefl o,one_mul zero] using [subst_rawData]

private theorem axis_agreement (q o J : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] crossEquivalent nameF RawCharacterStridedName.nameF (centerData q o J)
      (rawData q o one one zero zero one zero) := by
  have H32 := le_congr (.eqRefl one) (Common.mul_one_right _).eqSymm
    (Common.one_le_succ (Γ := Γ) (num 31))
  have H4 := le_congr (.eqRefl one) (Common.mul_one_right _).eqSymm
    (Common.one_le_succ (Γ := Γ) (num 3))
  have h := RetainedFullReportEvaluatorAgreement.cross_agreement_at_vertex
    q o J one zero one zero hq ho (le_refl one) H32 H4 (zero_le _) (zero_le _)
  exact cross_data_congr _ _ _ _ _ _ (.eqRefl _) (raw_data_at_one q o) h

private theorem axis_source (q o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] RawCharacterStridedName.source q o one one zero zero one zero (num 16) := by
  have phase := RetainedWideVertexAgreement.vertex_ordinate_bound
    (Γ := Γ) one zero zero (le_refl one) (zero_le _)
  have e : Γ ⊢[PRAAx] ComplexPhase.coefficient zero (one*zero) one ≐
    ComplexPhase.coefficient zero zero one := by
    ipra_congr (ComplexPhase.coefficient zero (var 0) one : PTm 1)
      with [one_mul zero] using [ComplexPhase.subst_coefficient]
  have le32 : Γ ⊢[PRAAx] le one ((two*num 16)*one) :=
    positive_product _ _ (positive_product two (num 16) (Common.one_le_succ one)
      (Common.one_le_succ (num 15))) (le_refl one)
  exact .andI hq (.andI ho (.andI (le_refl one) (.andI le32 (.andI (le_refl one)
    (.andI (GaussianRationalReciprocal.bound_congr e (.eqRefl _) (.eqRefl _) phase)
      (Common.one_le_succ (num 15)))))))

private def rawCost (q : PTm n) : PTm n := stridedComparisonCost q zero (num 16)
/-- Pay the high-level sampling cost against the chosen margin scale. -/
def centerMarginClock (q Q : PTm n) : PTm n := binaryLength ((two+rawCost q)*(num 16*Q))

def centerClock (q : PTm n) : PTm n := centerMarginClock q q

/-- Exact cutoff used for the real-axis reciprocal prefix. -/
def centerCutoff (q s : PTm n) : PTm n := shortCutoff q (num 16*(s+binaryLength (num 4*q)))

theorem center_cutoff_large (q s : PTm n) :
    Γ ⊢[PRAAx] le (num 4*(q*q)) (centerCutoff q s) := by
  let k := binaryLength (num 4*q)
  let t := s+k
  have m : Γ ⊢[PRAAx] le t (two*(num 16*t)) :=
    le_congr (one_mul t) (by ipra_ring)
      (mul_le_mul_right t (positive_product _ _ (Common.one_le_succ one) (Common.one_le_succ (num 15))))
  have d : Γ ⊢[PRAAx] le (num 4*q) (dyadic (num 16*t)) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans (le_add_left k s) m))
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left q d)

/-- Transfer a reciprocal-prefix margin to the genuine center
observation, with the margin scale independent of the table modulus. -/
theorem center_lower_from_prefix (q o J s Q : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] squarePrincipal q o) (hQ : Γ ⊢[PRAAx] le one Q)
    (hs : Γ ⊢[PRAAx] le (centerMarginClock q Q) s)
    (margin : Γ ⊢[PRAAx] lower (exactValue q o (centerCutoff q s)) (num 3) (num 8*Q)) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (centerData q o J)) two (num 8*Q) := by
  let t := s+binaryLength (num 4*q)
  let Y := centerCutoff q s
  let D := num 16*Q
  let B := num 8*Q
  let v := binaryLength ((Y*two)*D)
  let p := inputPrecision s Y
  let c := phasePrecisionFloor p+halfTurnClock (totientT q) v
  let K := p+v
  let U := shortPrefix Y q o c K p one one zero zero one
  let W := ap2 RawCharacterStridedName.nameF s (rawData q o one one zero zero one zero)
  let Z := ap2 nameF s (centerData q o J)
  let X := exactValue q o Y
  have hq' := Common.one_le_of_pos hq
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 15)) hQ
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hQ
  have close := cross_diagonal_at s (axis_agreement q o J hq' ho)
  have prune : Γ ⊢[PRAAx] distanceBounded W U (rawCost q) (unit s) :=
    strided_name_against_prefix s t q o c K p one one zero zero one zero (num 16)
      (axis_source q o hq' ho) (le_add_right _ _) (zero_le _) (le_add_right _ _)
      (le_add_right _ _) (le_refl _)
  have dz : Γ ⊢[PRAAx] distanceBounded Z U (two+rawCost q) (unit s) :=
    distance_triangle_same _ _ _ _ _ _ (unit_positive s) close prune
  have first : Γ ⊢[PRAAx] distanceBounded Z U one D :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive s) hD
      (le_congr (.eqRefl _) (one_mul _).eqSymm
        (le_trans (binary_length_correct _).andE₁ (unit_monotone hs))) dz
  have approx : Γ ⊢[PRAAx] distanceBounded U X (Y*two) (unit v) :=
    prefix_distance q o c K p v Y hq ho hh (le_add_left _ _) (le_add_left _ _)
  have second : Γ ⊢[PRAAx] distanceBounded U X one D :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive v) hD
      (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_length_correct ((Y*two)*D)).andE₁) approx
  have both := distance_triangle_same Z U X one one D hD first second
  have err : Γ ⊢[PRAAx] distanceBounded X Z one B :=
    distance_radius_mono _ _ _ _ _ _ hD hB (le_of_eq_add (d := zero) (by
      dsimp only [B,D]
      ipra_ring)) (distance_symmetric _ _ _ _ hD both)
  exact lower_after_error X Z two one B (le_refl one) hB
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) margin) err

/-- A period-count margin at any scale between `1 + φ(q)/2` and `q` survives
the transfer from the exact prefix to the original Taylor name at one. -/
theorem center_lower_of_count (q o J s L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] squarePrincipal q o)
    (hL : Γ ⊢[PRAAx] le (succ (half (Totient.phi q))) L) (hLq : Γ ⊢[PRAAx] le L q)
    (hs : Γ ⊢[PRAAx] le (centerMarginClock q L) s) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (centerData q o J)) two (num 8 * L) :=
  center_lower_from_prefix q o J s L hq ho hh (le_trans (Common.one_le_succ _) hL) hs
    (exact_value_lower_of_count q o L _ hq ho hh hL
      (le_trans (mul_le_mul_left (num 4) (sq_le_sq hLq)) (center_cutoff_large q s)))

/-- A positive margin for every sufficiently precise observation of the
original Taylor name at the real center. -/
theorem center_lower (q o J s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] squarePrincipal q o) (hs : Γ ⊢[PRAAx] le (centerClock q) s) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (centerData q o J)) two (num 8*q) :=
  center_lower_of_count q o J s q hq ho hh (half_totient_succ_le (modulus_two_le q o hq ho)) (le_refl q) hs

/-- Apartness with the same count-dependent scale in both clock terms. -/
theorem center_apart_of_count (q o J L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] squarePrincipal q o)
    (hL : Γ ⊢[PRAAx] le (succ (half (Totient.phi q))) L) (hLq : Γ ⊢[PRAAx] le L q) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart nameF
      (centerMarginClock q L + binaryLength (num 8 * L)) (centerData q o J) :=
  GaussianRationalLowerOrder.apart_of_eventual_lower nameF (centerData q o J) (centerMarginClock q L)
    two (num 8 * L) Common.one_le_two
    (positive_product _ _ (Common.one_le_succ (num 7)) (le_trans (Common.one_le_succ _) hL))
    (fun t ht => center_lower_of_count q o J t L hq ho hh hL hLq ht)

def apartClock (q : PTm n) : PTm n := centerClock q+binaryLength (num 8*q)

/-- The generated real character's actual original Taylor name is apart from
zero at the center, for a computed object-iPRA clock. -/
theorem center_apart (q o J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] squarePrincipal q o) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart nameF (apartClock q) (centerData q o J) :=
  center_apart_of_count q o J q hq ho hh (half_totient_succ_le (modulus_two_le q o hq ho)) (le_refl q)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRealAxisCenter
