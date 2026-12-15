import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGramRoute
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.Algebra.FiniteSeries.PairingColumns

/-! Obtain a routed coupling from the scalar resolution of the linear forms.

Both the multiplicities and the series on which the matrix acts are
fixed before the power or the edge is chosen. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries
  (networkForm subst_networkForm packed_variable_support packed_variable_homogeneous
   network_form_support network_form_homogeneous network_form_vanish matrixProgram
   correctionProgram matrix_program_at correction_program_at correctionOrder
   subst_correctionOrder matrix_correction_order)

theorem pair_resolution (p I R S d Q b m T B e M W H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (route : Γ ⊢[PRAAx] gramRoute p I R S Q b m T e M W H) :
    let L := volume Q b m
    Γ ⊢[PRAAx] formPairing p I R S (wordLength d L) L M (variableTable p I d L) W e H ≐
      routedSum p d Q b m T e I := by
  refine Prf.eqTrans ?_ (routed_sum_pairs _ _ _ _ _ _ _ _ hp.andE₁ hI).eqSymm
  refine pairing_columns routedPairBody _ _ _ _ _ _ _ _ _ _ _ _ hp hI hR ?_
  ipra_enter [hu] with [hp,hI,hR,perm,route] using [subst_prime,pw,subst_siteMap,subst_gramRoute,
    subst_routedPairsData,subst_volume,subst_wordLength,subst_variableTable]
  ipra_scope u sh Δ shifting [p,I,d,Q,b,m]
  refine (jet_mul_congr _ _ _ _ _
    (jet_power_congr _ _ _ _ _ (variable_at p' I' d' (volume Q' b' m') u hu) (.eqRefl _))
    (resolved_variable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hI hR perm route hu)).eqTrans ?_
  exact (packed_pair_independent _ _ _ _ _ _ _ _ _ hp.andE₁ hI hR).eqTrans
    (routed_pair_at _ _ _ _ _ _ _ _ _).eqSymm

#print axioms pair_resolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
