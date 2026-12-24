import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerMembership
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows

/-! # Integral factors for the intertwiner congruences -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem factorMatrix factor_of_columns columns_of_factor)
open RationalCoprimeResidue (weight_border)
open RationalIntegralBlocks (integerRect integer_regular integer_mul integer_border)
open RationalKernelProduct (scalar_rows)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m W h Y B u Z R : PTm n}

theorem intertwiner_factor (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (mz : Γ ⊢[PRAAx] latticeMem (intertwiner E W d m h) d Z) :
    let R := factorMatrix (border m d) (matMul (regRep E d Z) W d d h) d h
    Γ ⊢[PRAAx] integerRect R d h ⋏ matEq (matMul (regRep E d Z) W d d h) (scaleMat (natCode m) R d h) d h := by
  intro R
  have pos := le_congr (.eqRefl one) (weight_border m d).eqSymm (pw_one_le hm d)
  have t := factor_of_columns (integer_border m d) pos (integer_mul (integer_regular ord.andE₂.andE₁ iz) iw)
    ((intertwiner_membership ord iw hm iz).iffMp mz)
  exact .andI t.andE₁ (matEq_trans (matEq_symm t.andE₂) (scalar_rows m R h d))

theorem intertwiner_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (ir : Γ ⊢[PRAAx] integerRect R d h)
    (eq : Γ ⊢[PRAAx] matEq (matMul (regRep E d Z) W d d h) (scaleMat (natCode m) R d h) d h) :
    Γ ⊢[PRAAx] latticeMem (intertwiner E W d m h) d Z := by
  have pos := le_congr (.eqRefl one) (weight_border m d).eqSymm (pw_one_le hm d)
  refine (intertwiner_membership ord iw hm iz).iffMpr ?_
  exact columns_of_factor (integer_border m d) pos ord.andE₂.andE₂.andE₂.andE₂
    (integer_mul (integer_regular ord.andE₂.andE₁ iz) iw) ir
    (matEq_trans (scalar_rows m R h d) (matEq_symm eq))

#print axioms intertwiner_factor
#print axioms intertwiner_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
