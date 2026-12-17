import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWidth
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceJointTransition

/-! # Generator allowance and dimensions of a projected transition -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalIntegralProjection (rank rank_le)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem TraceLift.image_width {F S t d k r : PTm n}
    (bound : Γ ⊢[PRAAx] le (rank (matMul F S t d k) t k) r) :
    let a := rank (matMul F S t d k) t k
    Γ ⊢[PRAAx] firstWidth a d r ≐ a := by
  have dim := rank_le (Γ := Γ) (matEq_refl (matMul F S t d k) t k)
  exact (congrMonus (.eqRefl d) (congrMonus (.eqRefl d) (Common.monus_monus_of_le bound))).eqTrans
    (Common.monus_monus_of_le dim)

namespace TraceDiagram.FrameMaps

theorem fits_width {X p h r E O H Q U V b j j' t t' e d C Y : PTm n} {s : Side n}
    (col : j = j') (row : t = t')
    (ok : Γ ⊢[PRAAx] fits X p h r s E (matMul C Y t' d d) Q O H U V b j' t' e d) :
    Γ ⊢[PRAAx] fits X p h r s E (matMul C Y t d d) Q O H U V b j t e d := by
  rw [col,row]
  exact ok

#print axioms fits_width
#print axioms TraceLift.image_width

end TraceDiagram.FrameMaps
end LeanProofs.IPRA.Analysis.PairedDiscriminants
