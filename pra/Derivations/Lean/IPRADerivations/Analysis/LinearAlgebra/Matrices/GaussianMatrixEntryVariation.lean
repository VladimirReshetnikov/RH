import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionErrors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorEnergy
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicFactorBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Real operator error from Gaussian entry errors

An entry error of at most P/Q in an m by m Gaussian matrix gives
a squared Hilbert–Schmidt error of at most 2 m² P²/Q² on realification.
The slightly larger numerator 1 + 2 m P is positive even for the empty
matrix or an exact comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra
  (matSub_at subst_matSub)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianCharacteristicFactorBounds (entryDistances entry_distance_at subst_entryDistances)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalMatrixAlgebra (identityMat matEq_refl)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (hsNormSq hsNormSq_congr_matEq)
open RationalNaturalProducts (multiply_interchange)
open RationalRealification (doubleMetric)
open RationalSignedInteger (natCode_multiply natCode_order)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m P Q : PTm n}

theorem difference_radius (h : Γ ⊢[PRAAx] entryDistances A B m P Q) :
    Γ ⊢[PRAAx] radius (SpreadCodedMatrixAlgebra.matSub A B m m) m m P Q := by
  unfold radius columnRadius
  ipra_enter [hj,hi] with [h] using [subst_entryDistances,subst_matSub,subst_bounded,subst_cell]
  ipra_rw [matSub_at _ _ _ _ _ _ hi hj] using [subst_bounded]
  exact entry_distance_at _ _ _ _ _ _ _ h hi hj

def errorNumerator (m P : PTm n) := succ (two*m*P)

ipra_subst errorNumerator

theorem hs_error (hq : Γ ⊢[PRAAx] le one Q) (h : Γ ⊢[PRAAx] entryDistances A B m P Q) :
    let G := doubleMetric (identityMat m) m
    let D := matSub (realified A m m) (realified B m m) (m*two) (m*two)
    let C := errorNumerator m P
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (Q*Q)) (hsNormSq G G D (m*two) (m*two)))
      (natCode (C*C)) := by
  intro G D C
  have diff := realizes_sub (matEq_refl (Γ := Γ) (realified A m m) _ _)
    (matEq_refl (realified B m m) _ _)
  have equality := (hsNormSq_congr_matEq (G₁ := G) (G₂ := G) diff).eqTrans (realified_energy _ _ _)
  have pair := multiply_monotone _ _ _ (natCode_nonnegative two) (total_of_radius hq (difference_radius h))
  have bound := rationalLE_congr (multiply_interchange _ _ _) (natCode_multiply _ _) pair
  refine transitive (rationalLE_congr (multiply_congr (.eqRefl _) equality.eqSymm) (.eqRefl _) bound)
    (natCode_order _ _ ?_)
  dsimp only [C,errorNumerator]
  ipra_le!

#print axioms difference_radius
#print axioms subst_errorNumerator
#print axioms hs_error

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
