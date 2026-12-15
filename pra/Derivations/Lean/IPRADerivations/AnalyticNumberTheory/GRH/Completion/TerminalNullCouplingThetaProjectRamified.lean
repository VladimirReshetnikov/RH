import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSquare
import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.JetMapGaps
import IPRADerivations.Algebra.FiniteSeries.ProjectedScalars

/-! Project the complete ramified expansion, including its two different representatives of one half. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open MonicProjection (lowZero subst_lowZero)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open ModularArithmetic (halfUnit subst_halfUnit half_reduction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries (half_projection)

theorem project_head_half (p Q D I R S s N A : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I zero s (pairT p I))
    (hh : Γ ⊢[PRAAx] homScale projectBody Q D p I (pairT p I) (halfUnit Q) (halfUnit p)) :
    Γ ⊢[PRAAx] projectJet p I N (headHalf Q D R S N A) ≐
      headHalf p I zero s N (projectJet p I N A) := by
  refine (jet_map_scale_to _ _ _ _ _ _ _ _ _ _ hh).eqTrans ?_
  exact jet_scale_congr _ _ _ (.eqRefl _) (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ h)

theorem project_ramified_series (p Q D I R S s N A t : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I zero s (pairT p I))
    (hh : Γ ⊢[PRAAx] homScale projectBody Q D p I (pairT p I) (halfUnit Q) (halfUnit p)) :
    Γ ⊢[PRAAx] projectJet p I N (ramifiedSeries Q D R S N A p t) ≐
      ramifiedSeries p I zero s N (projectJet p I N A) p t := by
  have gap := jet_map_gap_row projectBody Q D R S p I zero s _ N A p one (succ t) zero h
  refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  refine jet_add_congr _ _ _ (project_head_half _ _ _ _ _ _ _ _ _ h hh) ?_
  refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  exact jet_add_congr _ _ _ ((jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (jet_add_congr _ _ _ gap gap)) (jet_map_diagonal_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ h)

#print axioms project_head_half
#print axioms project_ramified_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
