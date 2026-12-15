import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.Integral
import IPRADerivations.Foundations.PowerBlocks

/-! # Splitting powers into the final entry and its preceding factors -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Foundations.SequenceProducts
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerWhole (p W D J A m t : PTm n) :=
  quo (exponentialGrade p W (blockMap blockGrade p J A m) m + t) (W*D)
ipra_subst powerWhole

def powerTail (p W D J A X m t : PTm n) :=
  let e := exponentialWhole p W D (blockMap blockLast p J A m) m
  pw p (monus (powerWhole p W D J A m t) e) * entryProduct (blockMap blockPrefix p J X m) m
ipra_subst powerTail

theorem power_whole_le (p W D J A m t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (exponentialWhole p W D (blockMap blockLast p J A m) m)
      (powerWhole p W D J A m t) :=
  Division.quo_mono (Common.pos_of_one_le (Common.one_le_mul _ _ hW hD))
    (le_trans (add_le_add_left _ (block_grade_sum p J A m (le_trans Common.one_le_two hp.andE₁))) (le_add_right _ _))

theorem power_numerator (p W D J A X m t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] pw p (powerWhole p W D J A m t) * entryProduct (blockMap blockProduct p J X m) m ≐
      powerTail p W D J A X m t * (pw p (exponentialWhole p W D (blockMap blockLast p J A m) m) *
        entryProduct (blockMap blockLast p J X m) m) := by
  have split := eq_add_of_le (power_whole_le p W D J A m t hp hW hD)
  refine (congrMul ((congrAp2 powF split (.eqRefl _)).eqTrans (pw_add _ _ _))
    (block_product p J X m (le_trans Common.one_le_two hp.andE₁))).eqTrans ?_
  unfold powerTail
  ipra_ring

#print axioms power_whole_le
#print axioms power_numerator

end LeanProofs.IPRA.Analysis.GradedExponential
