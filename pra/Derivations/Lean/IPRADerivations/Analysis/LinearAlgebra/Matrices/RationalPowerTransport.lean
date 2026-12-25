import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularTransport

/-! # Transport along the powers of a regular operator

The intertwining law on the basis implies a single scaled identity
for the entire regular representation. It does not assume a field
or invertibility of J. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalRegularTransport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockRank (regular_comm)
open RationalCyclicAction (power subst_power commute_power)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  inRegAlg_regRep regRep subst_regRep subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F e a J T d i : PTm n}

def powerTransport (E J T d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    matEq (matMul (Syn.shift J) (entry (Syn.shift E) (var 0)) (Syn.shift d) (Syn.shift d) (Syn.shift d))
      (matMul (power (Syn.shift T) (Syn.shift d) (var 0)) (Syn.shift J) (Syn.shift d)
        (Syn.shift d) (Syn.shift d)) (Syn.shift d) (Syn.shift d))

ipra_subst powerTransport [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_matMul,subst_entry,subst_power]

theorem powerTransport_at (law : Γ ⊢[PRAAx] powerTransport E J T d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (matMul J (entry E i) d d d) (matMul (power T d i) J d d d) d d := by
  ipra_elim law at i with [hi] using [powerTransport,subst_matEq,subst_matMul,subst_entry,subst_power]

theorem scaled_identity (x : PTm n) (src : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (dst : Γ ⊢[PRAAx] isCommRatAlg F a d) (reg : Γ ⊢[PRAAx] inRegAlg F a d T)
    (law : Γ ⊢[PRAAx] powerTransport E J T d) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (regRep F d (matMul J e d d one)) J d d d) (regRep E d x) d d d)
      (matMul (regRep F d (matMul J x d d one)) J d d d) d d := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [src,dst,reg,law] using [subst_matEq,subst_matMul,subst_stdCol,
    subst_regRep,subst_isCommRatAlg,subst_inRegAlg,subst_powerTransport]
  ipra_scope i sh _
  exact scaled_column (sh x) src dst hi (powerTransport_at law hi)
    (commute_power i (regular_comm dst (inRegAlg_regRep _ _ _ _ dst.andE₁) reg))
    (commute_power i (regular_comm dst (inRegAlg_regRep _ _ _ _ dst.andE₁) reg))

#print axioms subst_powerTransport
#print axioms powerTransport_at
#print axioms scaled_identity

end LeanProofs.IPRA.Analysis.RationalRegularTransport
