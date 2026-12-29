import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalTailMask
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteErrors
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance

/-! # Comparing two rational quantities by a masked expansion

Approximate the first quantity by a finite sum and the second
by a deletion from that sum. Only the tail may be deleted.
The two approximation errors and one absolute tail bound suffice
for the distance test, with no dependence on the number of masks. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 17400

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra


open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalMetric (bounded)
open RationalAbsoluteProduct (three_errors)
open RationalArgmin (rationalLE subst_rationalLE reflexive transitive)
open RationalArithmetic (add subst_add)
open RationalDivision (subtract subst_subtract)
open RationalGaussianEmbedding (embed bounded_abs_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F E H : PTm 2} {L N x z u A B T : PTm n}

def tailComparison (F E H : PTm 2) (L N x z u A B T : PTm n) :=
  let e := scalarAbs (subtract A (sum F N x))
  let g := scalarAbs (subtract (maskedSum F H N x u) B)
  tailEnvelope F E L N x z ⋏ rationalLE (add (add e (sum E N z)) g) (fraction one T)

ipra_subst tailComparison [subst_tailEnvelope,subst_rationalLE,subst_add,subst_scalarAbs,
  subst_subtract,subst_sum,subst_maskedSum,subst_fraction]

theorem tailComparison.bound (ht : Γ ⊢[PRAAx] le one T)
    (k : Γ ⊢[PRAAx] tailMask H L N u)
    (h : Γ ⊢[PRAAx] tailComparison F E H L N x z u A B T) :
    Γ ⊢[PRAAx] bounded (embed (subtract A B)) one T := by
  refine (bounded_abs_iff _ _ ht).iffMpr (transitive ?_ h.andE₂)
  exact three_errors (reflexive _) (tailEnvelope.bound h.andE₁ k) (reflexive _)

#print axioms tailComparison.bound

end LeanProofs.IPRA.Analysis.RationalFiniteSum
