import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixCoordinates

/-! # Use a rank measured in real coordinates in the complex orbit test

The ambient projector need not come with a complex structure. Keep its
actual rank v, with a factor of two on the other side of the estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative natCode_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalClearedSums (average_cancel)
open RationalDivision (rationalEq_refl multiply_rationalEq_congr)
open RationalEnergyComparison (cancel_scale)
open RationalGaussianProduct (project)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra (identityMat)
open RationalNaturalProducts (multiply_interchange)
open RationalProjectedEnergy (repeatAction repeatData singleBound)
open RationalRealification (doubleMetric orbitSum_realify)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {G W N m s u v b : PTm n}

def rankBound (U : PTm 2) (G W N m s v b u : PTm n) :=
  rationalLE (multiply (natCode (v * pw b (num 4)))
    (secondMoment (compressions U) s N (orbitData G W m s u)))
    (natCode (N*two*((pw b (num 4) + num 9)*s*s)))

theorem singleBound_of_rankBound (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] le one N)
    (bound : Γ ⊢[PRAAx] rankBound U G W N m s v b u) :
    Γ ⊢[PRAAx] singleBound (repeatAction U) (doubleMetric G m) (doubleMetric (identityMat s) s)
      (realified W m s) N (m*two) (s*two) v b (repeatData m two u) := by
  have rows := orbit_of_parts U G N u (coordinates (Γ := Γ) W m s)
  have eq := (orbitSum_realify U (project W m s) (imaginary W m s) N u gs gp
    (sym s) (pivots s)).eqTrans (multiply_congr (.eqRefl _) (complexSum_eq_secondMoment rows))
  unfold singleBound
  apply cancel_scale hn
  unfold rankBound at bound
  refine rationalLE_congr ?_ ?_ (multiply_monotone _ _ _ (natCode_nonnegative two) bound)
  · refine Prf.eqSymm ((multiply_interchange _ _ _).eqTrans ?_)
    refine (multiply_rationalEq_congr (rationalEq_refl _) (average_cancel _ hn)).eqTrans ?_
    exact (multiply_congr (.eqRefl _) eq).eqTrans (multiply_interchange _ _ _)
  · exact (natCode_multiply _ _).eqTrans
      ((natCode_congr (by ipra_ring)).eqTrans (natCode_multiply _ _).eqSymm)

#print axioms singleBound_of_rankBound

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
