import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldBounds

/-! Evaluate a product of arbitrary selected coupling powers on the same linear assignment, with an arbitrary prefactor. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_evaluates (p F S H M d N Q b m E U A L J B r z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes U B Q r)
    (ha : Γ ⊢[PRAAx] labelRange A L r)
    (hd : Γ ⊢[PRAAx] le (couplingTotal p (chosenExponents E A L) J L) d) :
    let q := pw p (succ H)
    let X := assignment q F M d N z (volume Q b m)
    Γ ⊢[PRAAx] blockEvaluates q F (selectedSeries p F S H M d N Q b m E U A L) z (selectedValues p F S H X Q b m E U A L) L := by
  dsimp only [blockEvaluates]
  ipra_enter [hi] with [hp,perm,ha,hd] using
    [subst_prime,subst_routes,subst_labelRange,subst_couplingTotal,subst_chosenExponents,
      subst_selectedSeries,subst_selectedValues,subst_assignment,subst_volume,pw]
  ipra_scope i sh Δ shifting [p,F,S,H,M,d,N,Q,b,m,E,U,A,L,J,B,r,z]
  have he := selected_edge_lt _ _ _ _ ha hi
  have h := (route_at _ _ _ _ _ perm he).andE₁
  have hk := chosen_power_lt _ _ _ _ _ _ _ hp hd hi
  let X := assignment (pw p' (succ H')) F' M' d' N' z' (volume Q' b' m')
  have a := selected_series_at p' F' S' H' M' d' N' Q' b' m' E' U' A' L' i hi
  have bval := selected_value_at p' F' S' H' X Q' b' m' E' U' A' L' i hi
  refine Prf.eqTrans ?_ bval.eqSymm
  ipra_rw [a] using [subst_eval]
  exact eval_coupling p' F' S' H' M' d' N' Q' b' m' (entry U' (entry A' i))
    (pw p' (entry E' (entry A' i))) (entry B' (entry A' i)) z' hp h hk

theorem eval_selected_product (p F S H M d N Q b m E U A L J B r z P : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes U B Q r)
    (ha : Γ ⊢[PRAAx] labelRange A L r)
    (hd : Γ ⊢[PRAAx] le (couplingTotal p (chosenExponents E A L) J L) d) (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p (succ H)
    let X := assignment q F M d N z (volume Q b m)
    Γ ⊢[PRAAx] eval q F (blockExpansion p F S H P J (selectedSeries p F S H M d N Q b m E U A L) L) z ≐
      poweredValues p F S H (eval q F P z) J (selectedValues p F S H X Q b m E U A L) L := by
  intro q X
  exact eval_block_expansion p F S H P J (selectedSeries p F S H M d N Q b m E U A L)
    L z (eval q F P z) (selectedValues p F S H X Q b m E U A L) hp hF (.eqRefl _)
    (selected_evaluates p F S H M d N Q b m E U A L J B r z hp perm ha hd)

#print axioms selected_evaluates
#print axioms eval_selected_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
