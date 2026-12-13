import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleOrder

/-! Replace a supported column by its product formula at every
sample, without needing support at the other sample indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.ConciseIPRA
namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def pathSamples (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m R k H : PTm 1) : PTm 3 :=
  let i := var 0
  let x := var 2
  pathMonomial (twoShifts p) (twoShifts D) (twoShifts I) (inst2 W i x) (twoShifts N)
    (inst2 A i x) (twoShifts J) (inst2 B i x) (twoShifts m) (twoShifts R) (twoShifts k)
    (twoShifts H) (var 1)

theorem path_samples_at (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m R k H i s : PTm 1) :
    inst3 (pathSamples p D I W N A J B m R k H) i s (var 0) =
      pathMonomial p D I (inst2 W i (var 0)) N (inst2 A i (var 0)) J (inst2 B i (var 0)) m R k H s := by
  simp only [pathSamples,inst3,subst_pathMonomial,read_two_shifts,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem supported_linear_as_product (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m R k r H s : PTm 1)
    (live : a.supportedCell (theory M x) (linearSamples p D I W N A J B m R k r H) s)
    (d : PTm 1) :
    (inst3 (linearSamples p D I W N A J B m R k r H) d s (var 0) ≐
      inst3 (pathSamples p D I W N A J B m R k H) d s (var 0)) ∈ theory M x := by
  obtain ⟨i,_,nz⟩ := live
  rw [linear_samples_at] at nz
  rw [linear_samples_at,path_samples_at]
  have ctx := prepend nz (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx
    (linear_as_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (item ctx 0))

#print axioms path_samples_at
#print axioms supported_linear_as_product

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
