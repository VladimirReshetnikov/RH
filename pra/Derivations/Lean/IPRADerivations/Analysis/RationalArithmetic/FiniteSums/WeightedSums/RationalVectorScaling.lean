import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.EvalTactics

/-! # Scalar multiplication of a rational vector of internal length -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalVectorScaling

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open RationalArithmetic (multiply subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scaleBody : PTm 2 :=
  multiply (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def scale (m x Y : PTm n) := sequence scaleBody m (pairT x Y)
ipra_subst scale [subst_sequence]

theorem scale_at (m x Y l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (scale m x Y) l ≐ multiply x (entry Y l) := by
  refine (sequence_decode scaleBody hl).eqTrans ?_
  ipra_eval [scaleBody,subst_multiply,subst_entry]

#print axioms scale_at

end LeanProofs.IPRA.Analysis.RationalVectorScaling
