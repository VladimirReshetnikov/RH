import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchReader
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchSign

/-! # Reading the sign of the imaginary generator at a lift address

The reader uses only the first index and the generator list. Thus
all columns and labels over one sample use the same branch. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianImaginaryBranch (flag subst_flag)
open TerminalGeneratorReadback (value subst_value)
open TerminalLiftPayload.Family (info read address)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (J m : PTm 1) (d : Data 1) (A T U i j h : PTm 1)

def signReader : PTm 2 :=
  let G := fstT (sndT (fstT (sndT (var 1))))
  flag (value (outputReader J) (outputReader m) (entry G (fstT (var 0))))

theorem sign_read :
    Γ ⊢[PRAAx] read (signReader J m) i j h U (info d A T (var 0)) ≐
      flag (value J m (entry d.generator i)) := by
  let w := info d A T (var 0)
  have term (b : PTm 1) : Γ ⊢[PRAAx] Syn.subst ![address i j h,pairT U w] (outputReader b) ≐ b :=
    output_read b d A T U i j h
  have gen : Γ ⊢[PRAAx] fstT (sndT (fstT (sndT (pairT U w)))) ≐ d.generator := by
    unfold w info
    ipra_pair_simp
  have idx : Γ ⊢[PRAAx] fstT (address i j h) ≐ i := fst_pair _ _
  simp only [signReader,TerminalLiftPayload.Family.read,inst2,subst_flag,subst_value,subst_entry,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [term J,term m,gen,idx] using [subst_flag,subst_value,subst_entry]

#print axioms sign_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
