import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchAdjoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabelTests

/-! # Computing the last projection from its address

The address contains the embedding index, the column and the class.
The second input holds the packet and the query. The diagram, the
mask and the squared denominator can be fixed at the query while
the direction and precision can depend on the whole address. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPolarSample (rootSample subst_rootSample)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadCodedMatrixAlgebra (matScale subst_matScale)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalLiftCredit (levelWidth)
open TerminalLiftPayload.Family (info read address)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def outputReader (a : PTm 1) : PTm 2 :=
  inst2 (Syn.shift a) (var 0) (sndT (sndT (sndT (var 1))))

theorem output_read (a : PTm 1) (d : Data 1) (A T U i j h : PTm 1) :
    Γ ⊢[PRAAx] read (outputReader a) i j h U (info d A T (var 0)) ≐ a := by
  have fixed : inst2 (Syn.shift a) (address i j h) (var 0) = a := subst_shift_unary _ _
  unfold TerminalLiftPayload.Family.read outputReader
  rw [inst2,subst_inst2]
  simp only [subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine Prf.eqTrans (t := inst2 (Syn.shift a) (address i j h) (var 0))
    (congrInst2 _ (.eqRefl _) ?_) (by rw [fixed]; exact .eqRefl _)
  unfold info
  ipra_pair_simp

variable (s : Inputs) (x t mask Y : PTm 1) (H c : PTm 2)

def projection :=
  let m := outputReader (levelWidth s x t (nearRank x))
  let k := outputReader (lowerWidth s x t mask)
  matScale (rootSample one (outputReader Y) (succ H) c)
    (adjoint (outputReader (branchMap s x t mask)) m k) k m

theorem projection_read (d : Data 1) (A T U i j h : PTm 1) :
    let w := info d A T (var 0)
    let run := fun f => read f i j h U w
    let z := rootSample one Y (succ (run H)) (run c)
    let m := levelWidth s x t (nearRank x)
    let k := lowerWidth s x t mask
    Γ ⊢[PRAAx] run (projection s x t mask Y H c) ≐ matScale z (adjoint (branchMap s x t mask) m k) k m := by
  intro w run z m k
  have term (b : PTm 1) : Γ ⊢[PRAAx] Syn.subst ![address i j h,pairT U w] (outputReader b) ≐ b :=
    output_read b d A T U i j h
  simp only [run,projection,TerminalLiftPayload.Family.read,inst2,subst_matScale,subst_rootSample,subst_adjoint,
    one,PTm.subst_zero,PTm.subst_succ]
  ipra_rw [term Y,term (branchMap s x t mask),term (levelWidth s x t (nearRank x)),
    term (lowerWidth s x t mask)] using [subst_matScale,subst_adjoint,subst_rootSample]

#print axioms output_read
#print axioms projection_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
