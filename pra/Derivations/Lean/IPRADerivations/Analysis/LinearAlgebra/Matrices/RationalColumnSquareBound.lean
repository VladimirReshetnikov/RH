import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance

/-! # Entrywise control by a squared norm bound

Compare the rational squares directly, so that no extraction
of a square root or division by the dimension is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra


open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (abs_le_of_square_bound)
open GaussianRationalMetric (bounded subst_bounded)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalGaussianEmbedding (bounded_abs_iff embed subst_embed)
open RationalMatrixAlgebra (identityMat subst_identityMat smallEntries smallRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m B T i : PTm n}

def energyBound (A m B T : PTm n) :=
  rationalLE (hsNormSq (identityMat m) (identityMat one) A m one)
    (fraction (B*B) (T*T))

ipra_subst energyBound [subst_rationalLE,subst_hsNormSq,subst_identityMat,subst_fraction]

theorem energyBound.entry (ht : Γ ⊢[PRAAx] le one T) (e : Γ ⊢[PRAAx] energyBound A m B T)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (embed (cell A i zero)) B T := by
  apply (bounded_abs_iff _ B ht).iffMpr
  exact abs_le_of_square_bound ht (fraction_represents B T ht)
    (fraction_represents (B*B) (T*T) (Common.one_le_mul _ _ ht ht))
    (transitive (entry_square_le_energy A hi) e)

theorem energyBound.smallEntries (ht : Γ ⊢[PRAAx] le one T)
    (e : Γ ⊢[PRAAx] energyBound A m B T) :
    Γ ⊢[PRAAx] smallEntries A m one B T := by
  unfold RationalMatrixAlgebra.smallEntries smallRow
  ipra_enter [hi,hj] with [ht,e] using [subst_energyBound,subst_bounded,subst_embed,subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_bounded,subst_embed,subst_cell]
  exact energyBound.entry ht e hi

#print axioms energyBound.entry
#print axioms energyBound.smallEntries

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
