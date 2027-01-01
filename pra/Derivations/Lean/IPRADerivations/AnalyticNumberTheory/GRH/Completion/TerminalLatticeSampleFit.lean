import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianMatrixFit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrame

/-! At the chosen label the reference entries may themselves
approximate a common frame. Include their discrepancy in the
error and infer a height bound for the frame. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open TerminalCrossStack (stack)
open TerminalGeneratorFilling (rect row at_cell subst_rect)
open TerminalThetaRows (polynomials width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fit_block (left : Bool) (F P d c b N k G X z T Y E B J R : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le one R)
    (p : Γ ⊢[PRAAx] rect (TerminalThetaRows.observed F P d c b N k G X z) T (b*c) k E B R)
    (s : Γ ⊢[PRAAx] fits left T Y (b*c) k J R) :
    Γ ⊢[PRAAx] rect (stack left (polynomials F P d c b N k G X) (width d) (b*c) k z)
      Y (b*c) k (E+J) (J+B) R := by
  unfold rect row
  ipra_enter [hi,hj] with [hb,hr,p,s] using [subst_rect,subst_fits,TerminalCrossStack.subst_stack]
  exact fit_entry left hr (TerminalThetaRows.at_stack left _ _ _ _ _ _ _ _ _ _ _ _ hb hi hj)
    (at_cell p hi hj) (fit_at left s hi hj)

#print axioms fit_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
