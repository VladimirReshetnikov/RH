import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSupportRadius
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz

/-! Reduce the actual coefficient mass to one natural sum.
Every Euclidean radius is read at the same clock, so the only
loss in passing to coordinate absolute values is a factor two. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalL1 (qL1)
open GaussianRationalL1Algebra (qL1_of_bounded)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply_guard represents)
open RationalConvexSecants (scale multiply_natural_representation)
open RationalFiniteSum (canonical_equal)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open TerminalGeneratorProjection (target)
open TerminalGramProducer (ratio)
open TerminalRestrictedMass (size)
open TerminalRestrictedPaths (weights weight_at)
open TerminalSupportRadius (radius covers)
open TerminalThetaPolynomial (support)
open TerminalWeightedRow (mass massBody mass_at)
open private sum_represents from IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "rsum" => RationalFiniteSum.sum

def data (U m i k : PTm n) := pairT (pairT U m) (pairT i k)

def countBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  radius (target (cell (support (fstT a)) (var 0) zero) (sndT a) (fstT b)) (sndT b)

def amountBody : PTm 2 := ratio countBody (unit (sndT (sndT (var 1))))

def count (U m i X k : PTm n) := ap2 (sumF countBody) X (data U m i k)

ipra_subst data
ipra_subst count

theorem count_at (U m i k j : PTm n) :
    Γ ⊢[PRAAx] inst2 countBody j (data U m i k) ≐ radius (target (cell (support U) j zero) m i) k := by
  ipra_eval [countBody,data]

theorem amount_at (U m i k j : PTm n) :
    Γ ⊢[PRAAx] inst2 amountBody j (data U m i k) ≐ ratio (inst2 countBody j (data U m i k)) (unit k) := by
  ipra_eval [amountBody,data,ratio]
  unfold ratio
  ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 1) : PTm 2)
    with [(count_at U m i k j).eqSymm,.eqRefl (unit k)] using [RationalIntegerNormalization.subst_normalize,ZT.subst_ofNat]

theorem read (U m i X k : PTm n) :
    Γ ⊢[PRAAx] rsum amountBody X (data U m i k) ≐ ratio (count U m i X k) (unit k) := by
  have d := unit_positive (Γ := Γ) k
  refine canonical_equal _ _ _ _ _ _ (RationalFiniteSum.sum_well_formed _ _ _)
    (normalize_well_formed _ _ d) (sum_represents amountBody countBody X (data U m i k) (data U m i k)
      (unit k) d ?_) (normalize_preserves_value (ZT.ofNat (count U m i X k)) _ d) d d (ZT.derive rfl)
  ipra_enter [hj]
  ipra_scope j sh Δ shifting [U,m,i,k]
  exact scalar_congr (amount_at U' m' i' k' j).eqSymm (ZT.derive rfl) (.eqRefl _)
    (normalize_preserves_value (ZT.ofNat _) _ (unit_positive k'))

theorem compress (v k a : PTm n) (h : Γ ⊢[PRAAx] a ≐ radius v k) :
    Γ ⊢[PRAAx] rationalLE (qL1 v) (scale two (ratio a (unit k))) := by
  have d := unit_positive (Γ := Γ) k
  have b := qL1_of_bounded v a _ d
    (GaussianRationalReciprocal.bound_congr (.eqRefl _) h.eqSymm (.eqRefl _) (covers v k))
  have e := normalize_preserves_value (Γ := Γ) (ZT.ofNat a) _ d
  exact rationalLE_congr (.eqRefl _)
    (canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ d) (multiply_guard _ _)
      (normalize_preserves_value (ZT.ofNat (two*a)) _ d) (multiply_natural_representation two _ _ _ e)
      d d (ZT.derive rfl)) b

theorem bound (U m i X k : PTm n) :
    Γ ⊢[PRAAx] rationalLE (size U m i X) (scale two (ratio (count U m i X k) (unit k))) := by
  let x := data U m i k
  have r := (sum_homogeneous (Γ := Γ) amountBody X (natCode two) x).eqTrans
    (multiply_congr (.eqRefl _) (read U m i X k))
  refine rationalLE_congr (.eqRefl _) r ?_
  refine RationalFiniteSum.sum_monotone massBody (scaledBody amountBody) X
    (weights U m i X) (pairT (natCode two) x) ?_
  dsimp only [x]
  ipra_enter [hj]
  ipra_scope j sh Δ shifting [U,m,i,X,k]
  let x' := data U' m' i' k'
  have l := mass_at (Γ := Δ) (weights U' m' i' X') j
  ipra_rw [weight_at U' m' i' X' j hj] at l
  have r' := (scaled_term (Γ := Δ) amountBody j (natCode two) x').eqTrans
    (multiply_congr (.eqRefl _) (amount_at U' m' i' k' j))
  exact rationalLE_congr l.eqSymm r'.eqSymm (compress _ k' _ (count_at U' m' i' k' j))

#print axioms read
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportMass
