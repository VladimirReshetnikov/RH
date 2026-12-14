import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullForm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertForm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedInert
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedProducts
import IPRADerivations.Algebra.FiniteSeries.MapTaylor

/-! # Reduce a lifted correction to its inert gap series

One univariate coefficient table works for every row. Only the
linear form depends on the chosen row of the lifted matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_correction (f : PTm 2) (q p F R S t d L P M h x C X T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (cut : Γ ⊢[PRAAx] lt d (pw p T))
    (row : Γ ⊢[PRAAx] residueRow p F L P M h)
    (coeff : Γ ⊢[PRAAx] projectedTable f p F d x (inertSeries p F (residueRelation q p F R) t d C X)) :
    let r := residueRelation q p F R
    let N := wordLength d L
    Γ ⊢[PRAAx] projectJet p F N
      (taylorAt f q F R S N (succ d) (networkForm q F R S d L P h) x) ≐
        gapSeries p F r t N (networkForm p F r t d L M h)
          (positiveGaps two T) (inertTable p F r t T C X) T d := by
  intro r N
  have hom := full_hom q p F R S t hq hp.andE₁ hd hF hR
  have hr := residue_relation_lt q p F R (le_trans Common.one_le_two hp.andE₁)
  have form := full_form q p F R S t d L P M h hq hp.andE₁ hd hF hR row
  have data := inert_form_computed p F r t d L M h C X hp hF hr
  refine Prf.eqTrans ?_ (inert_form_gaps p F r t d L M h C X _ _ T hp hF hr cut data)
  refine Prf.eqTrans ?_ (eval_jet_congr _ _ _ _ _ _ form (.eqRefl _))
  refine jet_map_taylor projectBody f _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [hi] using [subst_inst2,subst_entry]
  have read := coeff.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inertSeries] at read
  exact (project_body _ _ _).eqTrans read

#print axioms full_correction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
