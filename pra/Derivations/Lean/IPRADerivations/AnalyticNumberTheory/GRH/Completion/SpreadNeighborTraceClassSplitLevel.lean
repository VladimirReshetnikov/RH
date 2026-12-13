import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrdinaryLevel

/-! The split-prime progression can simultaneously include the conductor of the quadratic factor. Every root position uses the original fullCount bound. This theorem concerns the cyclotomic component of the tensor. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.Analysis
open SpreadNeighborCyclotomic (offset subst_offset powerBasis form)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label below increasing)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts)
open GaussianPolynomialDeterminantTerms (cell)
open Totient (phi)

open SpreadNeighborTraceReduction (level level_guards ordinary_lower)
open FinalLevelPlaceCount (fullCount)

def progression (q : PTm n) := two*two*(num 9239*q)

theorem lower_modulus (hq : Γ ⊢[PRAAx] le two q)
    (ap : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] rem p q ≐ one := by
  have b : Γ ⊢[PRAAx] le two (progression q) := by
    unfold progression
    ipra_le! with [hq]
  have e : Γ ⊢[PRAAx] progression q ≐ q*(two*two*num 9239) := by unfold progression; ipra_ring
  exact (Division.rem_rem_of_mul (Common.pos_of_two_le hq) (Common.pos_of_two_le b) e).eqSymm.eqTrans
    ((congrAp2 remF ap (.eqRefl _)).eqTrans (Euler.rem_small hq hq))

theorem metric_at_level (X : PTm 1) (x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ap : Γ ⊢[PRAAx] rem p (progression (inst1 (level X) x)) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (fullCount (num 18480) (inst1 X x)))
    (hj : Γ ⊢[PRAAx] lt j (fullCount (num 18480) (inst1 X x))) :
    let q := inst1 (level X) x
    let k := offset q i j
    Γ ⊢[PRAAx] cell (form (powerBasis q)) i j ≐
      signed (pairing p q i j + p*p*correctionPlus p q k) (p*p*correctionMinus p q k) := by
  ipra_obtain ⟨hq,base,w⟩ := level_guards (Γ := Γ) X x
  exact metric hp hq (lower_modulus (ordinary_lower hq base).andE₁ ap)
    (lt_congr (.eqRefl _) w hi) (lt_congr (.eqRefl _) w hj)

#print axioms metric_at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
