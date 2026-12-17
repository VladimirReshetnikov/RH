import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct

/-! A locally integral family with a locally integral right inverse
tests the entire lattice. Even the exact clearing cost is unchanged,
irrespective of the number of redundant columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalLocalOptimalCarry (clearCost_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A W R m b k : PTm n}

private theorem recover (A m : PTm n)
    (e : Γ ⊢[PRAAx] matEq (matMul W R b k b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A W m b k) R m k b) A m b :=
  matEq_trans (matMul_assoc A W R m b k b)
    (matEq_trans (matMul_congr_right A m b b e) (matMul_id_right A m b))

theorem cost_split_right (A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (iw : Γ ⊢[PRAAx] integralRect p W b k) (ir : Γ ⊢[PRAAx] integralRect p R k b)
    (e : Γ ⊢[PRAAx] matEq (matMul W R b k b) (identityMat b) b b) :
    Γ ⊢[PRAAx] clearCost p (matMul A W m b k) m k ≐ clearCost p A m b :=
  le_antisymm (cost_integral_right _ _ _ _ _ _ hp iw)
    (le_congr (clearCost_congr_matEq _ _ _ _ _ hp (recover A m e)) (.eqRefl _)
      (cost_integral_right _ _ _ _ _ _ hp ir))

theorem integral_split_right (hp : Γ ⊢[PRAAx] prime p)
    (iw : Γ ⊢[PRAAx] integralRect p W b k) (ir : Γ ⊢[PRAAx] integralRect p R k b)
    (e : Γ ⊢[PRAAx] matEq (matMul W R b k b) (identityMat b) b b)
    (wf : Γ ⊢[PRAAx] wellFormedRect A m b) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p (matMul A W m b k) m k) (integralRect p A m b) :=
  .andI (.impI (integralRect_congr_matEq _ _ _ _ _ hp.wk wf.wk
      (matEq_symm (recover A m e.wk)) (integralRect_matMul _ _ _ _ _ _ hp.wk Prf.hyp0 ir.wk)))
    (.impI (integralRect_matMul _ _ _ _ _ _ hp.wk Prf.hyp0 iw.wk))

#print axioms cost_split_right
#print axioms integral_split_right

end LeanProofs.IPRA.Analysis.RationalLocalClearing
