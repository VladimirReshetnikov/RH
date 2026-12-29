import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss

/-! # Comparing two actions through a scaled local section

If U has a right inverse up to a factor of p^r at the chosen precision,
agreement after multiplication by U gives agreement after scaling by p^r.
First clear the rational action by p^c, so the two costs add in the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scalarMat scaleMat_eq_mul_right scaleMat_mul_right
  integralRect_scaleMat)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s c r U V Z Y W X T m h d : PTm n}

theorem scaled_section_agreement (hp : Γ ⊢[PRAAx] prime p)
    (iz : Γ ⊢[PRAAx] integralRect p Z d m) (iy : Γ ⊢[PRAAx] integralRect p Y d m)
    (iv : Γ ⊢[PRAAx] integralRect p V h m)
    (sec : Γ ⊢[PRAAx] modAt p s (matMul U V m h m) (scalarMat (natCode (pw p r)) m) m m)
    (eq : Γ ⊢[PRAAx] modAt p s (matMul Z U d m h) (matMul Y U d m h) d h) :
    Γ ⊢[PRAAx] modAt p s (scaleMat (natCode (pw p r)) Z d m)
      (scaleMat (natCode (pw p r)) Y d m) d m := by
  have z := congrAt hp (leftAt hp iz sec) (matMul_assoc _ _ _ _ _ _ _)
    (matEq_symm (scaleMat_eq_mul_right _ _ _ _))
  have y := congrAt hp (leftAt hp iy sec) (matMul_assoc _ _ _ _ _ _ _)
    (matEq_symm (scaleMat_eq_mul_right _ _ _ _))
  exact transAt hp (symmAt hp z) (transAt hp (rightAt hp eq iv) y)

private theorem combine_powers (p c r X m : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw p r)) (scaleMat (natCode (pw p c)) X m m) m m)
      (scaleMat (natCode (pw p (c+r))) X m m) m m :=
  matEq_trans (nat_scale_mul _ _ _ _ _)
    (nat_scale_congr _ _ _ ((mul_comm _ _).eqTrans (pw_add p c r).eqSymm))

theorem reading_transfer (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode (pw p c)) X m m) m m)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (iv : Γ ⊢[PRAAx] integralRect p V h m)
    (sec : Γ ⊢[PRAAx] modAt p s (matMul U V m h m) (scalarMat (natCode (pw p r)) m) m m)
    (act : Γ ⊢[PRAAx] matEq (matMul X U m m h) (matMul U T m h h) m h)
    (read : Γ ⊢[PRAAx] modAt p s (matMul W U m m h) (matMul U T m h h) m h) :
    Γ ⊢[PRAAx] modAt p s (scaleMat (natCode (pw p (c+r))) X m m)
      (scaleMat (natCode (pw p (c+r))) W m m) m m := by
  have iy := integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat p (pw p c) hp) iw
  have eq := scaleAt (pw p c) hp (transAt hp (eqAt hp act) (symmAt hp read))
  have scaled := congrAt hp eq (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
  exact congrAt hp (scaled_section_agreement hp ix iy iv sec scaled)
    (matEq_symm (combine_powers p c r X m)) (combine_powers p c r W m)

#print axioms scaled_section_agreement
#print axioms reading_transfer

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
