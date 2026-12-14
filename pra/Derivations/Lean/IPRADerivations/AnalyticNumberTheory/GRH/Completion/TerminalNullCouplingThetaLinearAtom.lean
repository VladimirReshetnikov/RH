import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShrinkAtom
import IPRADerivations.Algebra.FiniteSeries.AdditiveOccurrences

/-! # Linear reading of a routed atom

First expand the power of the paired variables. On the expanded
list each term depends linearly on the single edge coefficient. -/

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

theorem linear_degree_list (f : PTm 2) (q D p I x d U P V W h : PTm n)
    (lin : Γ ⊢[PRAAx] linearReduction f q D p I x)
    (val : Γ ⊢[PRAAx] inst2 f V x ≐ W) :
    Γ ⊢[PRAAx] jetMap f (wordLength d U) x (degreeList d U q D P V h) ≐
      degreeList d U p I P W h := by
  unfold degreeList
  refine additive_map_occurrences f degreeAddress listVector degreeAddress listVector
    q D p I x (wordLength d U) (count P)
    (listData d U q D P V h) (listData d U p I P W h) lin.andE₁ ?_ ?_
  · ipra_enter [_hj] using [subst_count,subst_listData]
    exact (degree_address_at _ _ _ _ _ _ _ _).eqTrans (degree_address_at _ _ _ _ _ _ _ _).eqSymm
  · ipra_enter [_hj] with [lin,val] using [subst_count,subst_listData,subst_linearReduction,subst_inst2]
    refine (congrInst2 f (list_vector_at _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (linear_reduction_scale f _ _ _ _ _ _ _ lin).eqTrans
      ((FiniteSeries.scalar_right_congr _ _ _ val).eqTrans (list_vector_at _ _ _ _ _ _ _ _).eqSymm)

theorem linear_atom (f : PTm 2) (p d Q b m T B e j F I x V W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le one F)
    (lin : Γ ⊢[PRAAx] linearReduction f p F p I x)
    (val : Γ ⊢[PRAAx] inst2 f (scalarVector p F one V) x ≐ scalarVector p I one W) :
    Γ ⊢[PRAAx] jetMap f (wordLength d (volume Q b m)) x (projectedAtom p d Q b m T e j F V) ≐
      projectedAtom p d Q b m T e j I W := by
  refine (jet_map_congr f _ _ (projected_atom_list _ _ _ _ _ _ _ _ _ _ _ hp perm hF)).eqTrans ?_
  exact (linear_degree_list f _ _ _ _ _ _ _ _ _ _ _ lin val).eqTrans
    (projected_atom_list _ _ _ _ _ _ _ _ _ _ _ hp perm hi).eqSymm

#print axioms linear_degree_list
#print axioms linear_atom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
