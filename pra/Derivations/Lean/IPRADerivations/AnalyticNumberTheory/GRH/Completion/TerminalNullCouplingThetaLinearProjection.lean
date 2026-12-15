import IPRADerivations.Algebra.FiniteSeries.SplitResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaExtendedProjection

/-! # Reduce the rows at full width and return after resolving them

The reduction of each lifted row uses the ordinary coordinatewise
remainder. An unrelated linear map reads the contracted output.
Its value on the embedded base is the only compatibility needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_projection (f g u : PTm 2) (p q F I P T d Q b m E A B Λ r M W H x y v Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] lt P (pw p F))
    (perm : Γ ⊢[PRAAx] routes A B Q r) (res : Γ ⊢[PRAAx] gramRoutes p F P T Q b m E A r M W H)
    (lin : Γ ⊢[PRAAx] linearReduction g p F p I y)
    (ret : Γ ⊢[PRAAx] residueReturn f g p F I x y)
    (sum : Γ ⊢[PRAAx] jetMap f (wordLength d (volume Q b m)) x Z ≐
      weightedSum u q F (wordLength d (volume Q b m)) H W v)
    (rows : Γ ⊢[PRAAx] extendedRows projectBody u p F P T d (volume Q b m) E
      (extendTable f d r x Λ) r M H (pairT p F) v) :
    Γ ⊢[PRAAx] projectJet p I (wordLength d (volume Q b m)) Z ≐
      projectedCoupling p d Q b m E A Λ I r := by
  let L := volume Q b m
  let N := wordLength d L
  let C := extendTable f d r x Λ
  let w := FiniteSeries.familyData p F P T N L M (variableTable p F d L) E C r d
  have lift := extend_linear_table f g p F I x y Λ r d ret
  have proj := project_linear q F p F (le_trans Common.one_le_two hp.andE₁) hq hd (le_refl _)
  have eq := additive_map_weighted projectBody u formSeriesBody q F p F (pairT p F) N H W v w
    proj.andE₁ proj.andE₂ rows
  refine (return_extended_sum f g _ _ _ _ _ N Z ret).eqSymm.eqTrans ?_
  refine (jet_map_congr g N y ((jet_map_congr projectBody N (pairT p F) sum).eqTrans eq)).eqTrans ?_
  exact linear_resolution g p F I P T d Q b m E A B C Λ r M W H y hp hi hF hP perm res lin lift

#print axioms linear_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
