import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFactors
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeRank
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePower

/-! # Orders of general linear groups at several places

Both tuple enumerations have the same order. A tuple consists of
independent choices at the places, so the single-place product
formula raises to the number of places, including zero. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field survivors tuple_total)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase subst_staircase)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p N : PTm n}

def tupleOrder (p N f : PTm n) := pw (staircase p N * reduced p N) f

ipra_subst tupleOrder [subst_staircase,subst_reduced,pw,subst_ap2]

theorem tuple_order (f : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] Tuple.total p N f ≐ tupleOrder p N f := by
  have e : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI hn hp)
  exact (Tuple.total_power N f hp.andE₁).eqTrans
    (congrAp2 powF (.eqRefl _) ((tuple_total one e).eqTrans (order hp hn)))

theorem survivors_order (f : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] survivors p N f ≐ tupleOrder p N f := by
  have e : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI hn hp)
  exact (tuple_total f e).eqSymm.eqTrans (tuple_order f hp hn)

theorem simultaneous_order (f : PTm n) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] Simultaneous.total q p N f ≐ tupleOrder q N f * tupleOrder p N f :=
  (Simultaneous.total_product N f hq.andE₁ hp.andE₁).eqTrans
    (congrMul (tuple_order f hq hn) (tuple_order f hp hn))

#print axioms tuple_order
#print axioms survivors_order
#print axioms simultaneous_order

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
