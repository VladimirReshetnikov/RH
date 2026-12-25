import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitRank
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumReflect
import IPRADerivations.Core.SumSplit

/-! # Reflection reverses the ranks of reduced residues

The suffix from P − a to P − 1 counts the same units as the interval
from 1 to a. For a unit a this includes one more unit than its rank. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (list_length)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P a j : PTm n}

private theorem suffix_at (ha : Γ ⊢[PRAAx] lt a P) (hj : Γ ⊢[PRAAx] lt j a) :
    Γ ⊢[PRAAx] inst2 (offB (sgB totBody)) j (pairT (monus P a) P) ≐
      inst2 (rflBody (shiftBody (sgB totBody))) j (pairT a P) := by
  have split : Γ ⊢[PRAAx] P ≐ (monus P a + j) + monus a j := by
    ipra_lc natEq (eq_add_of_le (le_of_lt ha)) + natEq (eq_add_of_le (le_of_lt hj))
  have index := (congrMonus split (.eqRefl (monus a j))).eqTrans (add_monus _ _)
  have rev := (congrSucc (congrMonus (fst_pair (Γ := Γ) a P) (.eqRefl (succ j)))).eqTrans
    (Totatives.monus_succ_of_lt hj).eqSymm
  rw [inst2_rflBody, inst2_shiftBody]
  refine (inst2_offB_pair _ _ _ _).eqTrans ((congrInst2 _ index.eqSymm (.eqRefl P)).eqTrans ?_)
  refine Prf.eqTrans ?_ (congrInst2 (sgB totBody) rev (snd_pair a P)).eqSymm
  rw [inst2_sgB, inst2_sgB, inst2_tot, inst2_tot]
  exact Common.congrSg (Common.congrEqb (Totatives.gcd_reflect (Totatives.monus_pos hj)
    (lt_of_le_of_lt (Common.monus_le_self a j) ha)) (.eqRefl one))

/-- The zero-based ranks of the two units sum to φ(P) − 1. -/
theorem rank_reflection (hP : Γ ⊢[PRAAx] le two P) (ha : Γ ⊢[PRAAx] lt a P)
    (ua : Γ ⊢[PRAAx] gcd a P ≐ one) :
    Γ ⊢[PRAAx] phi P ≐ unitRank P (monus P a) + succ (unitRank P a) := by
  let f := sgB totBody
  have count : Γ ⊢[PRAAx] unitRank P P ≐ phi P :=
    (list_length totBody P P).eqSymm.eqTrans (count_exact P)
  have cut := (eq_add_of_le (le_of_lt ha)).eqTrans (add_comm _ _)
  refine count.eqSymm.eqTrans ((congrAp2 (sumF f) cut (.eqRefl P)).eqTrans
    ((sum_split f _ _ P).eqTrans (congrAdd (.eqRefl _) ?_)))
  have suffix : Γ ⊢[PRAAx] ap2 (sumF (offB f)) a (pairT (monus P a) P) ≐
      ap2 (sumF (shiftBody f)) a P := by
    refine Prf.eqTrans ?_ (sum_reflect (shiftBody f) a P).eqSymm
    ipra_sum_congr [hj] with [ha] using [subst_pairT]
    exact suffix_at ha hj
  have empty : Γ ⊢[PRAAx] inst2 f zero P ≐ zero := by
    dsimp only [f]
    rw [inst2_sgB, inst2_tot]
    exact (Common.congrSg (Totatives.e_zero hP)).eqTrans Signum.sg_zero
  have live : Γ ⊢[PRAAx] inst2 f a P ≐ one := by
    dsimp only [f]
    rw [inst2_sgB, inst2_tot]
    exact (Common.congrSg (eqb_of_eq ua)).eqTrans (Signum.sg_succ zero)
  refine suffix.eqTrans ((add_zero _).eqSymm.eqTrans ?_)
  exact (congrAdd (.eqRefl _) empty.eqSymm).eqTrans ((sum_shift_balance f a P).eqTrans
    ((congrAdd (.eqRefl _) live).eqTrans (succ_eq_add_one _).eqSymm))

#print axioms rank_reflection

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
