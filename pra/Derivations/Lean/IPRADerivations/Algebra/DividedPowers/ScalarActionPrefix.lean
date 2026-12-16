import IPRADerivations.Algebra.DividedPowers.PointRestriction
import IPRADerivations.Algebra.DividedPowers.ScalarActionLeading

/-! # Read the leading coefficient at its own order

The multiplication polynomial has compatible normalized rows at
all lengths. To prove its leading term at i, it suffices to work
modulo T^(i+1), even for a variable index i. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TableRing (atLength)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem OrdinaryRing.fixed_prefix (q F R S d e A B : PTm n) (he : Γ ⊢[PRAAx] le e d)
    (fixed : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) A ≐ A)
    (eq : Γ ⊢[PRAAx] jetAct q F R S (succ e) (coeffUnit q F R S) A ≐ B) :
    Γ ⊢[PRAAx] sameThrough A B e := by
  unfold sameThrough
  ipra_enter [hj] with [he,fixed,eq] using [subst_jetAct,subst_coeffUnit,subst_entry]
  have long := Common.lt_succ_of_le (le_trans hj he)
  have short := Common.lt_succ_of_le hj
  exact (entry_congr fixed.eqSymm (.eqRefl _)).eqTrans
    ((jet_act_at _ _ _ _ _ _ _ _ long).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ _ short).eqSymm.eqTrans (entry_congr eq (.eqRefl _))))

variable [ModularCoefficients]

theorem OrdinaryRing.scalar_action_prefix (c : TableContext Γ) (a m e : PTm n)
    (he : Γ ⊢[PRAAx] le e c.N) :
    Γ ⊢[PRAAx] sameThrough (scalarAction c.q c.F c.R c.S c.N a m)
      (scalarAction c.q c.F c.R c.S e a m) e := by
  have eq := (of_jet_eq _).mp (scalar_action_restrict c a m e he)
  exact fixed_prefix _ _ _ _ _ _ _ _ he (scalar_action_fixed c a m)
    (eq.eqTrans (scalar_action_fixed (atLength c e) a m))

theorem Cleared.scalar_leading_extend (q F R S d a m i b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (lead : Γ ⊢[PRAAx] scalarLeading q F R S i a m i b) :
    Γ ⊢[PRAAx] scalarLeading q F R S d a m i b := by
  have data := lead.impE (Common.lt_succ_of_le (le_refl i))
  refine .impI ?_
  have hi : lt i (succ d) :: Γ ⊢[PRAAx] le i d := Common.le_of_lt_succ Prf.hyp0
  let c : TableContext (lt i (succ d) :: Γ) := ⟨q,F,R,S,d,hq.wk,hF.wk,hR.wk⟩
  have rows := scalar_action_prefix c a m i hi
  refine .andI ?_ ((same_through_at rows (le_refl _)).eqTrans data.andE₂.wk)
  have low := data.andE₁.wk (ψ := lt i (succ d))
  unfold jetVanish
  ipra_enter [hj,lt] with [rows,low] using [Foundations.SequencePrefix.subst_sameThrough,subst_jetVanish,subst_entry,subst_coeffZero]
  exact (same_through_at rows (le_of_lt lt)).eqTrans
    (jet_vanish_at _ _ _ _ _ _ low (Common.lt_succ_of_le (le_of_lt lt)) lt)

#print axioms OrdinaryRing.scalar_action_prefix
#print axioms Cleared.scalar_leading_extend

end LeanProofs.IPRA.Algebra.DividedPowers
