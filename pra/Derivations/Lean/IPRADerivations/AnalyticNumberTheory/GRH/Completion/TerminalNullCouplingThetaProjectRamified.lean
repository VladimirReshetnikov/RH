import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSquare
import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.JetMapGaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.HalfReduction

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

theorem half_projection (p Q D I : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D)
    (op : Γ ⊢[PRAAx] rem p two ≐ one) (oQ : Γ ⊢[PRAAx] rem Q two ≐ one) :
    Γ ⊢[PRAAx] homScale projectBody Q D p I (pairT p I) (halfUnit Q) (halfUnit p) := by
  unfold homScale
  ipra_enter with [hp,hQ,hdiv,hD,op,oQ] using [dvd,subst_halfUnit]
  refine (project_body _ _ _).eqTrans ?_
  refine (project_scale _ _ _ _ _ _ hp hQ hdiv hD).eqTrans ?_
  exact (scalar_residue_congr _ _ _ _ _ hp (half_reduction _ _ hp hQ hdiv op oQ)).eqTrans
    (scalar_right_congr _ _ _ (project_body _ _ _).eqSymm)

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

#print axioms half_projection
#print axioms project_head_half
#print axioms project_ramified_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
