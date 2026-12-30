import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalModularFactorCost

/-! # Adding independent corrections to a matrix at a prime

The cost of clearing a sum is subadditive. After division by p^e the
cost depends only on the matrix modulo p^e. Thus two contributions
can be paid for with different ranks and different denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalBlockMatrices (hcatMat vcatMat integralRect_vcatMat)
open RationalBlockTriangular (matAdd matMul_hcat_vcat matAdd_congr_matEq)
open RationalLocalModuleLength (pInvPow)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub matSub_sub_cancel scaleMat_sub matSub_congr_matEq)
open RationalMatrixValuation (modAt symmAt divide_integral)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m b e A B X Y r s D E U V d f : PTm n}

theorem clearCost_add (A B m b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (clearCost p (matAdd A B m b) m b) (clearCost p A m b + clearCost p B m b) := by
  let I := identityMat b
  have unit := integralRect_identityMat p b hp
  have stack := integralRect_vcatMat p I I b b b unit unit
  have pay := cost_integral_right p (hcatMat A B m b b) _ m (b+b) b hp stack
  have eq := matEq_trans (matMul_hcat_vcat (Γ := Γ) A B I I m b b b)
    (matAdd_congr_matEq (matMul_id_right A m b) (matMul_id_right B m b))
  exact le_congr (clearCost_congr_matEq _ _ _ _ _ hp eq) (.eqRefl _)
    (le_trans pay (clearCost_hcat p A B m b b hp))

theorem cost_of_modAt (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] modAt p e A B m b) :
    let u := pInvPow p e
    Γ ⊢[PRAAx] clearCost p (scaleMat u A m b) m b ≐ clearCost p (scaleMat u B m b) m b := by
  intro u
  have half {P Q : PTm n} (h : Γ ⊢[PRAAx] modAt p e P Q m b) :
      Γ ⊢[PRAAx] le (clearCost p (scaleMat u P m b) m b) (clearCost p (scaleMat u Q m b) m b) := by
    let Z := scaleMat u P m b
    have paid := cost_integral_remainder Z hp (divide_integral hp h)
    have id := matEq_trans (matSub_congr_matEq (matEq_refl (Γ := Γ) Z m b) (scaleMat_sub u P Q m b))
      (matSub_sub_cancel Z (scaleMat u Q m b) m b)
    exact le_congr (.eqRefl _) (clearCost_congr_matEq _ _ _ _ _ hp id) paid
  exact le_antisymm (half eq) (half (symmAt hp eq))

theorem cost_of_two_factors (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] modAt p e A (matAdd X Y m b) m b)
    (hd : Γ ⊢[PRAAx] le one d) (hf : Γ ⊢[PRAAx] le one f)
    (ix : let P := scaleMat (pInvPow p e) X m b
          Γ ⊢[PRAAx] integralRect p (scaleMat (natCode d) P m b) m b)
    (iy : let Q := scaleMat (pInvPow p e) Y m b
          Γ ⊢[PRAAx] integralRect p (scaleMat (natCode f) Q m b) m b)
    (fx : Γ ⊢[PRAAx] matEq (matMul D E m r b) (scaleMat (pInvPow p e) X m b) m b)
    (fy : Γ ⊢[PRAAx] matEq (matMul U V m s b) (scaleMat (pInvPow p e) Y m b) m b) :
    Γ ⊢[PRAAx] le (clearCost p (scaleMat (pInvPow p e) A m b) m b)
      (r * val p d + s * val p f) := by
  have same := (cost_of_modAt hp eq).eqTrans
    (clearCost_congr_matEq _ _ _ _ _ hp (scaleMat_add (pInvPow p e) X Y m b))
  exact le_congr same.eqSymm (.eqRefl _) (le_trans (clearCost_add _ _ _ _ hp)
    (Common.add_le_add (cost_of_scaled_factor hp hd ix fx) (cost_of_scaled_factor hp hf iy fy)))

#print axioms clearCost_add
#print axioms cost_of_modAt
#print axioms cost_of_two_factors

end LeanProofs.IPRA.Analysis.RationalLocalClearing
