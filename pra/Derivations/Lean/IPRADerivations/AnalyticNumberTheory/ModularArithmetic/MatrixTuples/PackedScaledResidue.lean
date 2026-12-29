import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameScalePrecision

/-! # Representatives for finite residues in a scaled frame

Record a+k digits after passing to the scaled frame. Lifting this
code and undoing the change of frame recovers k digits of the
original matrix. Every in-range code is recovered exactly by reading
its representative in scaled coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k e i A m b r B C D U K j : PTm n}

def scaledResidue (p a k B C D U m b r K : PTm n) :=
  localPack p (a+k) m m (inScaledFrame p a B C D U m b r K)

def scaledSample (p a k B C D U m b r j : PTm n) :=
  fromScaledFrame p a B C D U m b r (rationalLift (pw p (a+k)) m m j)

ipra_subst scaledResidue [subst_localPack,subst_inScaledFrame,subst_ap2]
ipra_subst scaledSample [subst_fromScaledFrame,subst_rationalLift,subst_ap2]

theorem scaledResidue_sample (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (hj : Γ ⊢[PRAAx] lt j (size (pw p (a+k)) m m)) :
    Γ ⊢[PRAAx] scaledResidue p a k B C D U m b r
      (scaledSample p a k B C D U m b r j) ≐ j := by
  have eq := inScaledFrame_fromScaledFrame a (rationalLift (pw p (a+k)) m m j) hp f
  have ir := integral_rationalLift (pw p (a+k)) m m j hp
  have ii := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) eq ir
  exact (localPack_congr (a+k) hp ii ir eq).eqTrans (localPack_rationalLift_self hp hj)

theorem scaledSample_at (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (ii : Γ ⊢[PRAAx] integralRect p (inScaledFrame p a B C D U m b r K) m m) :
    let j := scaledResidue p a k B C D U m b r K
    Γ ⊢[PRAAx] modAt p k K (scaledSample p a k B C D U m b r j) m m := by
  have hj := localPack_lt (a+k) m m (inScaledFrame p a B C D U m b r K) hp
  have e := modAt_of_localPack_eq hp ii (integral_rationalLift _ _ _ _ hp)
    (localPack_rationalLift_self hp hj).eqSymm
  exact congrAt hp (frameScale_push_at hp f e) (matEq_symm (fromScaledFrame_inScaledFrame a K hp f))
    (matEq_refl _ _ _)

theorem scaledSample_integral (hp : Γ ⊢[PRAAx] prime p) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (h : Γ ⊢[PRAAx] modAt p k K (scaledSample p a k B C D U m b r j) m m) :
    Γ ⊢[PRAAx] integralRect p (scaledSample p a k B C D U m b r j) m m :=
  integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
    (transfer hp (of_integral hp ik) (lowerAt (zero_le _) h))

#print axioms scaledResidue_sample
#print axioms scaledSample_at
#print axioms scaledSample_integral

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
