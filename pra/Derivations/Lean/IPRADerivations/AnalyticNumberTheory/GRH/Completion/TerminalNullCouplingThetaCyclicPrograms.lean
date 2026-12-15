import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullRows
import IPRADerivations.Algebra.FiniteSeries.TaylorMoments

/-! # Programs for the base powers and the forms of a fixed copy -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceData (q D B T d L t m K a w c : PTm n) :=
  tripleData q D B T d L (pairT t m) (pairT (pairT K a) (pairT w c))
ipra_subst traceData [subst_tripleData]

def tracePowerBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let e := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  let b := fstT z
  let k := fstT (sndT z)
  let y := sndT (sndT z)
  tracedPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT e) (sndT e)
    (fstT b) (sndT b) (fstT k) (sndT k) (fstT y) (sndT y) (var 0)

theorem trace_power_at (q D B T d L t m K a w c j : PTm n) :
    Γ ⊢[PRAAx] inst2 tracePowerBody j (traceData q D B T d L t m K a w c) ≐
      tracedPower q D B T d L t m K a w c j := by
  ipra_eval [tracePowerBody,traceData,tripleData,subst_tracedPower]

def copyFormBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let e := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  let y := sndT z
  networkForm (fstT u) (sndT u) (fstT v) (sndT v) (fstT e) (sndT e) (fstT z)
    (fstT y * var 0 + sndT y)

theorem copy_form_at (q F R S d L P w c h : PTm n) :
    Γ ⊢[PRAAx] inst2 copyFormBody h (tripleData q F R S d L P (pairT w c)) ≐
      networkForm q F R S d L P (w*h+c) := by
  ipra_eval [copyFormBody,tripleData,subst_networkForm]

theorem copied_power_cells (q F R S Z d L t m K a w c j V : PTm n) :
    let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let x := tripleData q F R S d L P (pairT w c)
    let z := taylorData q F R S (wordLength d L) x V
    Γ ⊢[PRAAx] copiedPowers (powerCell copyFormBody) q F R S Z d L t m K a w c j (pairT j z) := by
  dsimp only
  unfold copiedPowers
  ipra_enter [_hh] using [subst_taylorData,subst_wordLength,subst_tripleData,
    subst_copyMatrix,subst_fourierTable]
  refine (power_cell_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact jet_power_congr _ _ _ _ _ (copy_form_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)

#print axioms trace_power_at
#print axioms copy_form_at
#print axioms copied_power_cells

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
