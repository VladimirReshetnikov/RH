import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffTotal

/-! Distribute a common scalar over the final-letter contributions and compare the total modulo the base prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (address subst_address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open Primes (prime)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)

def paidColumn : PTm 2 := fstT (var 1) * inst2 columnTotalBody (var 0) (sndT (var 1))

def paidData (p F S H M d N b m s t r k j l c : PTm n) :=
  pairT c (pairT m (productData p F S H M d N b m s t r k j l))
ipra_subst paidData

theorem paid_body_at (v c x : PTm n) :
    Γ ⊢[PRAAx] inst2 paidColumn v (pairT c x) ≐ c * inst2 columnTotalBody v x := by
  ipra_eval [paidColumn,subst_inst2]
  unfold columnTotalBody
  rw [inst2_oB]
  exact .eqRefl _

theorem paid_column_at (p F S H M d N b m s t r k j l c v : PTm n) :
    Γ ⊢[PRAAx] inst2 paidColumn v (paidData p F S H M d N b m s t r k j l c) ≐
      c * columnBlock p F S H M d N b m s t r k j l v :=
  (paid_body_at _ _ _).eqTrans (congrMul (.eqRefl _)
    (column_total_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

theorem paid_column_sum (p F S H M d N b m s t r k j l c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (c * pairedCoefficient p F S H M d N b m s t r k j l) p ≐
      rem (ap2 (sumF paidColumn) N (paidData p F S H M d N b m s t r k j l c)) p := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have small := rem_of_multiple_precision _ _ _ (productTotal p F S H M d N b m s t r k j l)
    (pw_one_le pos _) pos ((pw_succ p H).eqTrans (mul_comm _ _))
  have eq := column_total_eq_product (Γ := Γ) p F S H M d N b m s t r k j l
  refine (rem_mul_congr (Common.pos_of_one_le pos) (.eqRefl _) small).eqTrans ?_
  refine congrAp2 remF ((congrMul (.eqRefl _) eq.eqSymm).eqTrans (Prf.eqSymm ?_)) (.eqRefl _)
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_hv] using [paidData,subst_productData]
  exact paid_body_at _ _ _

#print axioms paid_body_at
#print axioms paid_column_at
#print axioms paid_column_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
