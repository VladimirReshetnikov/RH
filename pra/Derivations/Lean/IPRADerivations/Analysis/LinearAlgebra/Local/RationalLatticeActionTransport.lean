import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Transporting integral coordinates through a matrix action

From A = KL, LP = SB and KS = RG we obtain AP = R(GB).
The columns of P give integral coordinates for the transported image. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G B K L S R P d : PTm n}

theorem transport_columns (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (iy : Γ ⊢[PRAAx] integerRect (matMul R (matMul G B d d d) d d d) d d)
    (it : Γ ⊢[PRAAx] integerRect P d d)
    (kl : Γ ⊢[PRAAx] matEq (matMul K L d d d) A d d)
    (ks : Γ ⊢[PRAAx] matEq (matMul K S d d d) (matMul R G d d d) d d)
    (lp : Γ ⊢[PRAAx] matEq (matMul L P d d d) (matMul S B d d d) d d) :
    Γ ⊢[PRAAx] columnsIn A (matMul R (matMul G B d d d) d d d) d d := by
  refine columns_of_factor ia pa hd iy it ?_
  exact ipra_chain matEq_trans [matMul_congr_left P d d d (matEq_symm kl),
    matMul_replace_right K d lp, matMul_replace_left B d ks, matMul_assoc R G B d d d d]

#print axioms transport_columns

end LeanProofs.IPRA.Analysis.RationalCosetCode
