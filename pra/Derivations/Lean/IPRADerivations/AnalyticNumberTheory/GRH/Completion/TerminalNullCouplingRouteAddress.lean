import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRouteRows

/-! Routing a flattened address changes only the site. Both the row
and the coefficient number stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open MinorSubst (address subst_address)

theorem routed_address (b m T s r a : PTm n)
    (hr : Γ ⊢[PRAAx] lt r b) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] routedIndex (b*m) T (address b m s r a) ≐ address b m (entry T s) r a := by
  have small := Order.mul_add_lt_mul hr ha
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) small)
  have e : Γ ⊢[PRAAx] address b m s r a ≐ b*m*s + (r*m+a) := by
    unfold address
    ipra_ring
  have split := div_mod_unique_at pos e small
  unfold routedIndex
  ipra_rw [split.andE₁,split.andE₂] using [subst_entry]
  unfold address
  ipra_ring

theorem origin_gamma_offset (p F S H X Q b m T k l i a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (Q*b)) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] inst2 (offB originGammaBody) a (pairT (i*m) (sourceRowsData p F S H X b m T k l)) ≐
      inst2 sourcePairBody a
        (sourcePairData p F S H X b m (quo i b) (entry T (quo i b)) (rem i b) k l) := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hi))
  have div := div_mod_at (x := i) pos
  have addr : Γ ⊢[PRAAx] i*m+a ≐ address b m (quo i b) (rem i b) a :=
    congrAdd (congrMul (div.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) (.eqRefl _)) (.eqRefl _)
  refine (inst2_offB_pair _ _ _ _).eqTrans ((origin_gamma_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (source_pair_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  unfold sourcePair
  ipra_rw [addr,routed_address b m T (quo i b) (rem i b) a div.andE₂ ha] using
    [subst_entry,subst_liftMul,subst_liftPower,subst_routedIndex]

#print axioms routed_address
#print axioms origin_gamma_offset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
