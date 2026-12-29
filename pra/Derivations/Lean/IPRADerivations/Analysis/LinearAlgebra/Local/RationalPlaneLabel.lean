import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCompression

/-! # Action of a scaled projector on rectangular labels

On a label B X U, multiplication by A on the left and cI−A on
the right each contribute one factor c. The formula requires
only the two one-sided bounds from the local Smith cut. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 17100

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat integralRect_scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub)
open RationalMatrixValuation
open RationalRadicalConjugacy (embed compress)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k a A B C D U X m b r : PTm n}

def remainder (a A m : PTm n) := matSub (scaleMat (natCode a) (identityMat m) m m) A m m

def sandwich (a A X m : PTm n) := matMul (matMul A X m m m) (remainder a A m) m m m

ipra_subst remainder [subst_matSub,subst_scaleMat,subst_natCode,subst_identityMat]
ipra_subst sandwich [subst_matMul,subst_remainder]

theorem integral_remainder (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] integralRect p (remainder a A m) m m :=
  integralRect_matSub hp (integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat _ _ hp)
    (integralRect_identityMat _ _ hp)) ia

theorem quotient_scalar (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ua : Γ ⊢[PRAAx] bound p (matMul U A r m m) r m (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k (matMul U (remainder a A m) r m m) (scaleMat (natCode a) U r m) r m := by
  refine symmAt hp (of_equal hp ?_ ua)
  unfold remainder
  ipra_mat_expr

theorem embed_integral (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (ix : Γ ⊢[PRAAx] integralRect p X b r) :
    Γ ⊢[PRAAx] integralRect p (embed B U X m b r) m m :=
  integralRect_matMul _ _ _ _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp ib ix) iu

theorem sandwich_embed (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (ix : Γ ⊢[PRAAx] integralRect p X b r)
    (ua : Γ ⊢[PRAAx] bound p (matMul U A r m m) r m (ZT.ofNat k))
    (ab : Γ ⊢[PRAAx] modAt p k (matMul A B m m b) (scaleMat (natCode a) B m b) m b) :
    let Y := embed B U X m b r
    Γ ⊢[PRAAx] modAt p k (sandwich a A Y m)
      (scaleMat (natCode a) (scaleMat (natCode a) Y m m) m m) m m := by
  have l := rightAt hp (rightAt hp (rightAt hp ab ix) iu) (integral_remainder a hp ia)
  have bx := integralRect_matMul _ _ _ _ _ _ hp ib ix
  have h := scaleAt a hp (leftAt hp bx (quotient_scalar a hp ua))
  unfold sandwich embed
  refine transAt hp (congrAt hp l ?_ (matEq_refl _ _ _)) (congrAt hp h ?_ ?_)
  · ipra_mat_mul
  · ipra_mat_expr
  · ipra_mat_expr

#print axioms integral_remainder
#print axioms quotient_scalar
#print axioms embed_integral
#print axioms sandwich_embed

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
