import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaZeroProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCauchy

/-! Sum vectors f(j, (i, x)) over i+j ≤ m. The outer fold runs
over i, and its last new summand in each row lies on i+j = m. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def triData (q F x m : PTm n) := pairT (pairT q F) (pairT x m)
ipra_subst triData

def triBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  residueVectorSumFold f (fstT a) (sndT a) (succ (monus (sndT b) (var 0))) (pairT (var 0) (fstT b))

theorem tri_at (f : PTm 2) (q F x m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (triBody f) i (triData q F x m) ≐
      residueVectorSumFold f q F (succ (monus m i)) (pairT i x) := by
  ipra_eval [triBody,triData,subst_residueVectorSumFold]

def diagonal (f : PTm 2) : PTm 2 :=
  let b := sndT (var 1)
  inst2 f (monus (sndT b) (var 0)) (pairT (var 0) (fstT b))

theorem diagonal_at (f : PTm 2) (q F x m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagonal f) i (triData q F x m) ≐ inst2 f (monus m i) (pairT i x) := by
  ipra_eval [diagonal,triData,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT q F) (pairT x m)
  exact congrInst2 f (congrMonus data.sndE (.eqRefl i)) (congrPairT (.eqRefl i) data.fstE)

def triangle (f : PTm 2) (q F x m : PTm n) :=
  residueVectorSumFold (triBody f) q F (succ m) (triData q F x m)
ipra_subst triangle [subst_residueVectorSumFold,subst_triData]

#print axioms subst_triData
#print axioms tri_at
#print axioms diagonal_at
#print axioms subst_triangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
