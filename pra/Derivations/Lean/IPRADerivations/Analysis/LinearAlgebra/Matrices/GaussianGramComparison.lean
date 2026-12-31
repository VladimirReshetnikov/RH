import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianUnitaryGain

/-! # Operator bounds by comparison with an approximate Gram matrix

For each positive denominator compare with a matrix independently
chosen at that precision. Only the numerator in the error estimate
and the proposed bound must be uniform. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (gram)
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (rationalLE)
open RationalArithmetic (add subst_add)
open RationalDivision (rationalEq_add_zero_left)
open RationalGaussianEmbedding (scalarZero)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalLoewnerPrecision (comparisons exact_order)
open RationalMatrixAlgebra (matEq_refl matEq_symm identityMat subst_identityMat)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalOrderLaws (rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k P Q R C : PTm n}

def upper (B k R : PTm n) :=
  loewnerLe (realified B k k) (scaleMat R (identityMat (k*two)) (k*two) (k*two)) (k*two)

def approximateGains (A m k R C : PTm n) :=
  Fm.all (le one (var 0) ⟶ squaredGain (Syn.shift A) (Syn.shift m) (Syn.shift k)
    (add (Syn.shift R) (fraction (Syn.shift C) (var 0))))

ipra_subst upper [subst_loewnerLe,subst_realified,subst_scaleMat,subst_identityMat]
ipra_subst approximateGains [Syn.shift_subst,Syn.subst_shift,subst_squaredGain,subst_add,subst_fraction]

theorem squaredGain_of_gram_distances (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] entryDistances (gram A m k) B k P Q) (b : Γ ⊢[PRAAx] upper B k R) :
    Γ ⊢[PRAAx] squaredGain A m k (add R (fraction (errorNumerator k P) Q)) :=
  loewnerLe_congr_matEq (matEq_symm (metricGram_realified _ _ _)) (matEq_refl _ _ _)
    (order_of_entry_distances hq h b)

theorem nonnegative_with_error (C : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] rationalLE scalarZero R) :
    Γ ⊢[PRAAx] rationalLE scalarZero (add R (fraction C Q)) :=
  rationalLE_of_rationalEq_left (rationalEq_add_zero_left scalarZero)
    (add_monotone _ _ _ _ h (fraction_order zero one C Q (le_refl _) hq (by ipra_le!)))

theorem exact_gain (h : Γ ⊢[PRAAx] approximateGains A m k R C) :
    Γ ⊢[PRAAx] squaredGain A m k R := by
  apply exact_order (C := C)
  simpa only [comparisons,approximateGains,squaredGain,Syn.shift,subst_identityMat,
    subst_metricGram,subst_realified,PTm.subst_mul,InductTactics.subst_two] using h

#print axioms subst_upper
#print axioms subst_approximateGains
#print axioms squaredGain_of_gram_distances
#print axioms nonnegative_with_error
#print axioms exact_gain

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
