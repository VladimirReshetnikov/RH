import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyPacked
import IPRADerivations.Algebra.FiniteSeries.JetMapOccurrences

/-! Reduction of a packed occurrence list preserves addresses, including repetitions. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_degree_list (p q D I R S d U P V h : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] dvd p q) (hi : Γ ⊢[PRAAx] le I D)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I zero zero (pairT p I)) :
    Γ ⊢[PRAAx] projectJet p I (wordLength d U) (degreeList d U q D P V h) ≐
      degreeList d U p I P (scalarVector p I one V) h := by
  unfold projectJet degreeList
  refine jet_map_occurrences projectBody degreeAddress listVector degreeAddress listVector
    q D R S p I zero zero (pairT p I) (wordLength d U) (count P)
    (listData d U q D P V h) (listData d U p I P (scalarVector p I one V) h) hom ?_ ?_
  · ipra_enter [_hj] using [subst_count,subst_listData,subst_scalarVector]
    exact (degree_address_at _ _ _ _ _ _ _ _).eqTrans (degree_address_at _ _ _ _ _ _ _ _).eqSymm
  · ipra_enter [_hj] with [hp,hq,hd,hi] using [subst_count,subst_listData,subst_scalarVector,dvd]
    refine (project_body _ _ _).eqTrans (Prf.eqTrans ?_ (list_vector_at _ _ _ _ _ _ _ _).eqSymm)
    refine (FiniteSeries.scalar_right_congr _ _ _ (list_vector_at _ _ _ _ _ _ _ _)).eqTrans ?_
    exact project_scale _ _ _ _ _ _ hp hq hd hi

#print axioms project_degree_list

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
