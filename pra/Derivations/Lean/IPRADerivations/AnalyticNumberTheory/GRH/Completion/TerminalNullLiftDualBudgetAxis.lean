import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualEstimate

/-! Apply the explicit transpose directly to all columns of one degree word under the iPRA binder. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.ConciseIPRA
open LiftDual (flipMatrix subst_flipMatrix adjoint_flip)
open ReplayLinear (axis duality dualColumn multiplicity)
open MinorSubst (degreeWord subst_degreeWord)
open VectorJet (rowVector)

variable {Γ : List (Fm PTm 1)}

theorem flip_axis (p F S P R d U N i J : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (word : Γ ⊢[PRAAx] degreeWord d N i d) :
    Γ ⊢[PRAAx] axis p F S P R d U N i J
      (LiftSubst.matrix p F S P (flipMatrix R N U) d N U) (var 0) := by
  unfold axis
  ipra_enter [_hj] with [hp,hF,word] using [ReplayLinear.subst_duality,subst_inst1,subst_degreeWord,
    Fermat.subst_prime]
  unfold duality
  refine .impI ?_
  simp only [LiftSubst.matrix_at,MinorLift.substitute_slot,Syn.shift,subst_flipMatrix] at hp hF word ⊢
  exact LiftDual.transpose _ _ _ _ _ _ _ _ _ _ _ hp.wk hF.wk (adjoint_flip _ _ _) word.wk Prf.hyp0

theorem flip_identity (p F S P R d U N i K J : PTm 1) (T : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hk : Γ ⊢[PRAAx] le K (succ P)) (word : Γ ⊢[PRAAx] degreeWord d N i d) :
    let C := LiftSubst.matrix p F S P (flipMatrix R N U) d N U
    Γ ⊢[PRAAx] dualColumn p K F d U i J T C ≐
      scalarVector (pw p K) F (multiplicity d N i)
        (rowVector p K F T (LiftSubst.matrix p F S P R d U N) J i) :=
  ReplayLinear.dual_identity p F S P R d U N i K J T _ hp hk word.andE₂
    (flip_axis p F S P R d U N i J hp hF word)

#print axioms flip_axis
#print axioms flip_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
