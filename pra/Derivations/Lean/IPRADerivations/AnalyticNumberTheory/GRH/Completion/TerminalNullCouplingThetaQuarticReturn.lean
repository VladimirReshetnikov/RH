import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSplitResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticEmbedding

/-! # Reading the original coefficients after the two quadratic extensions

The same two even-part projections used before reduction work
on residue vectors. Keep exactly the requested I coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_eval_output (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] reducedOutput monicEvalBody q J (monicEvalData q J r s X F) := by
  unfold reducedOutput
  ipra_enter with [hq] using [subst_scalarVector,subst_inst2,subst_monicEvalData]
  exact (FiniteSeries.scalar_right_congr _ _ _ (monic_eval_at _ _ _ _ _ _ _)).eqTrans
    ((monic_eval_reduced _ _ _ _ _ _ _ hq).eqTrans (monic_eval_at _ _ _ _ _ _ _).eqSymm)

theorem reduced_chain (f g : PTm 2) (q F x y : PTm n)
    (red : Γ ⊢[PRAAx] reducedOutput g q F y) :
    Γ ⊢[PRAAx] reducedOutput (coeffChain f g) q F (pairT x y) := by
  unfold reducedOutput
  ipra_enter with [red] using [subst_scalarVector,subst_inst2,subst_reducedOutput]
  exact (FiniteSeries.scalar_right_congr _ _ _ (coeff_chain_at _ _ _ _ _)).eqTrans
    ((reduced_output_at _ _ _ _ _ red).eqTrans (coeff_chain_at _ _ _ _ _).eqSymm)

theorem quartic_return (q p D I S s t u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) :
    let F := two*(two*D)
    let x := quarticData q p D s t u
    let y := pairT (quarticReturn q p D S s u) (pairT p I)
    let g := coeffChain quarticRetraction projectBody
    Γ ⊢[PRAAx] linearReduction g p F p I y ⋏ residueReturn quarticEmbedding g p F I x y := by
  intro F x y g
  have pos := le_trans Common.one_le_two hq
  have a := quartic_split_linear q p D S s t u hq hD
  have back := a.andE₁.andE₂.andE₂.andE₂
  have lin := linear_reduction_of_return _ _ _ _ _ _ _ _ _ _ _ a.andE₂.andE₁ back.andE₂
  refine split_residue _ _ _ _ _ _ _ _ _ pos hp hd hi back.andE₁ a.andE₂.andE₂ ?_ lin
  exact reduced_chain _ _ _ _ _ _ (monic_eval_output _ _ _ _ _ _ pos)

#print axioms monic_eval_output
#print axioms reduced_chain
#print axioms quartic_return

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
