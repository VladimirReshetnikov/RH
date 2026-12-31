import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowEnergy
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryEnergy
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRectangleBox

/-! # Finite search for isometries with a given denominator

For a metric with inverse diagonal bounded by one and trace w,
a denominator d puts every entry of the cleared matrix between
−dw and dw. This also covers dimension zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.QBody (unitDual subst_unitDual)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalColumnBudget (scalar subst_scalar)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalLocalInversion (scaleMat subst_scaleMat wellFormedRect_scaleMat)
open RationalMatrixAlgebra (matEq subst_matEq wellFormedRect_at)
open RationalMatrixSearch (inBox inBoxRow candidate address candidate_address)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace metricGram subst_metricGram)
open RationalNormalForm (normalize_fixed_point)
open RationalOrthogonalBasis (colVec_at)
open RationalPositiveDefiniteInverse (short_integer_coordinate)
open RationalSignedInteger (natCode subst_natCode)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H m d w γ i j : PTm n}

theorem isometry_entry
    (metric : Γ ⊢[PRAAx] unitDual H m)
    (tr : Γ ⊢[PRAAx] matTrace H m ≐ natCode w)
    (iso : Γ ⊢[PRAAx] matEq (metricGram H γ m m) H m m)
    (z : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) γ m m) m m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] le (scalar (cell (scaleMat (natCode d) γ m m) i j)) (d*w) := by
  let A := scaleMat (natCode d) γ m m
  have e := normalize_fixed_point (cell A i j)
    (wellFormedRect_at (wellFormedRect_scaleMat _ _ _ _) hi hj)
  ipra_rw [integer_at z hi hj] at e using [subst_normalize]
  exact short_integer_coordinate H _ m i (d*w) (numeratorOf (cell A i j)) metric.andE₁
    metric.andE₂.andE₁ metric.andE₂.andE₂
    (isometry_energy d metric.andE₁ metric.andE₂.andE₁ tr iso hj) hi
    ((colVec_at A m j i hi).eqTrans e.eqSymm)

theorem isometry_box
    (metric : Γ ⊢[PRAAx] unitDual H m)
    (tr : Γ ⊢[PRAAx] matTrace H m ≐ natCode w)
    (iso : Γ ⊢[PRAAx] matEq (metricGram H γ m m) H m m)
    (z : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) γ m m) m m) :
    Γ ⊢[PRAAx] inBox (scaleMat (natCode d) γ m m) m m (d*w) := by
  unfold inBox inBoxRow
  ipra_enter [hi,hj] with [metric,tr,iso,z] using [subst_unitDual,subst_matTrace,subst_natCode,
    subst_matEq,subst_metricGram,subst_integerRect,subst_scaleMat,subst_scalar,subst_cell]
  exact isometry_entry metric tr iso z hi hj

theorem isometry_candidate (hd : Γ ⊢[PRAAx] le one d)
    (metric : Γ ⊢[PRAAx] unitDual H m)
    (tr : Γ ⊢[PRAAx] matTrace H m ≐ natCode w)
    (iso : Γ ⊢[PRAAx] matEq (metricGram H γ m m) H m m)
    (z : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) γ m m) m m) :
    Γ ⊢[PRAAx] matEq γ (candidate d m m (d*w) (address γ d m m (d*w))) m m :=
  candidate_address hd z (isometry_box metric tr iso z)

#print axioms isometry_entry
#print axioms isometry_box
#print axioms isometry_candidate

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
