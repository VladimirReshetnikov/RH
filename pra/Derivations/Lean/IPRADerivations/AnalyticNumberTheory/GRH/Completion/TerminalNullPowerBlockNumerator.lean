import IPRADerivations.Foundations.PowerBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullExtraEstimate

/-! Separate the integral factor left after extracting one coupling
per exponential slot. Compute the root exponent from the full grade
once, allowing an additional nonnegative grade t from the prefactor. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
