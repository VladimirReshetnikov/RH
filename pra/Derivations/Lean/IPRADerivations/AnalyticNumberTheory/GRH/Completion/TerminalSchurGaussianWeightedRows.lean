import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianMatrixRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixScaleBound

/-! # Multiplying the signed integrand by a bounded complex coefficient

The coefficient may vary over the grid. Its uniform squared modulus
bound enters the common gain exactly once. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (scaledBody squaredGain_scaledBody)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {H D M C E m k R y x z T : PTm n} {F A B G : PTm 2}

def weights (G : PTm 2) (N z T : PTm n) :=
  let i : PTm (n+1) := var 0
  Fm.all (lt i (Syn.shift N) ⟶ rationalLE (qnormSq (inst2 G i (Syn.shift z))) (Syn.shift T))

ipra_subst weights [Syn.subst_shift,Syn.shift_subst,subst_rationalLE,subst_qnormSq,subst_inst2]

theorem scaled_tests (h : Γ ⊢[PRAAx] tests F A B H D M C E m k R y x)
    (hw : Γ ⊢[PRAAx] weights G (pw (two*M) D) z T) :
    Γ ⊢[PRAAx] tests (scaledBody F G) A B H D M C E m k (multiply T R)
      (pairT (pairT z y) (pairT m k)) x := by
  have row := h.allImpOpen
  refine .allImpI (.andI row.andE₁ (.andI ?_ row.andE₂.andE₂))
  simp only [Syn.shift,subst_pairT,subst_multiply]
  exact squaredGain_scaledBody row.andE₂.andE₁ hw.allImpOpen

#print axioms subst_weights
#print axioms scaled_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianMatrix
