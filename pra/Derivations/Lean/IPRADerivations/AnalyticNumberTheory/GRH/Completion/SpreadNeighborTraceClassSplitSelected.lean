import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerFinalSupply

/-! Choose the actual progression prime above an arbitrary requested lower bound. The tower supply and the degree readback are internal to the result. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.Analysis
open SpreadNeighborCyclotomic (offset subst_offset powerBasis form)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label below increasing)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts)
open GaussianPolynomialDeterminantTerms (cell)
open Totient (phi)

open SpreadNeighborTraceReduction (level level_guards)
open FinalLevelPlaceCount (fullCount)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrimeWindowTowerFinalSupply (tower_supply)

def choose (q F : PTm n) := SpreadNeighborPrime.select supplyThreshold (num 9239*q) F

theorem prime_at_level (X : PTm 1) (x F : PTm n) :
    let q := inst1 (level X) x
    let p := choose q F
    Γ ⊢[PRAAx] Primes.prime p ⋏ (rem p (progression q) ≐ one) ⋏ lt F p := by
  have hq := (level_guards (Γ := Γ) X x).andE₁
  exact SpreadNeighborPrime.selected supplyThreshold tower_supply (num 9239*inst1 (level X) x) F
    (by ipra_le! with [hq])

theorem selected_metric (X : PTm 1) (x F : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (fullCount (num 18480) (inst1 X x)))
    (hj : Γ ⊢[PRAAx] lt j (fullCount (num 18480) (inst1 X x))) :
    let q := inst1 (level X) x
    let p := choose q F
    let k := offset q i j
    Γ ⊢[PRAAx] cell (form (powerBasis q)) i j ≐
      signed (pairing p q i j + p*p*correctionPlus p q k) (p*p*correctionMinus p q k) := by
  have h := prime_at_level (Γ := Γ) X x F
  exact metric_at_level X x h.andE₁ h.andE₂.andE₁ hi hj

#print axioms selected_metric
#print axioms prime_at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
