import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTransport

/-! # A polynomial on a quotient at finite precision

A section needs to be a right inverse only modulo the chosen
prime power. An intertwining relation at that precision suffices
to compress every partial polynomial evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt congrAt symmAt transAt leftAt rightAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p k A B S T m r d y i : PTm n}

theorem scalarHorner_compressAt (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B r r)
    (ht : Γ ⊢[PRAAx] integralRect p T r m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (hi : Γ ⊢[PRAAx] le i (succ d))
    (sec : Γ ⊢[PRAAx] modAt p k (matMul S T m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul A S m m r) (matMul S B m r r) m r) :
    Γ ⊢[PRAAx] modAt p k (scalarHorner F A m d y i)
      (matMul (matMul S (scalarHorner F B r d y i) m r r) T m r m) m m := by
  have u := leftAt hp (scalarHorner_integral F i hp ha hf) sec
  have v := rightAt hp (scalarHorner_intertwinesAt F hp ha hb hf hi act) ht
  exact transAt hp (congrAt hp (symmAt hp u) (matEq_symm (matMul_id_right _ _ _))
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))) v

#print axioms scalarHorner_compressAt

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
