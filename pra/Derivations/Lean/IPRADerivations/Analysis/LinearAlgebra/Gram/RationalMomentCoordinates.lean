import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentParameters
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairPrograms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanConfig
import IPRADerivations.Combinatorics.WeightedTests.SpreadReferenceCounts

/-! # The two comparison scales for a coordinate of the moment

The equal-key rows use the square of the active residue power.
The mixed rows use the full level in the growing-rank estimate.
Both comparisons have the same base and place count. Use the
largest rate admitted by the final moment bound. This leaves
room for the minor estimate even on the equal-key rows. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.MomentParameters

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (guards)
open Rates (mixedData sameData mixedProgram sameProgram mixedInputs sameInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : MomentParameters n)

def paid :=
  le one a.divisor ⋏ le (pw (pw a.b (num 5)) (a.k*a.f)*a.amount)
    (pw a.level (a.k*a.f)*(a.divisor*a.identityAmount))

def upperDivisor := pw (pw a.b (num 5)) (a.k*a.f)

def upperAmount := pw a.level (a.k*a.f)*a.identityAmount

def leftCost (mixed : Bool) (ℓ : PTm n) :=
  if mixed then pw a.b (a.k*a.f) else a.upperDivisor*pw ℓ (two*(a.k*a.f))

def rightCost (mixed : Bool) :=
  if mixed then a.identityAmount else pw a.b (two*(a.k*a.f))*a.upperAmount

def comparisonData (mixed : Bool) (ℓ W : PTm n) :=
  if mixed then mixedData a.b (a.k*a.f) a.level (W*a.identityAmount) (W*a.upperAmount) a.upperDivisor
  else sameData (pw ℓ (two*(a.k*a.f))) a.upperDivisor (W*a.upperAmount)

def baseRates (mixed : Bool) (d T rank : PTm 2) (config : PTm 1) :=
  if mixed then mixedProgram d T rank config else sameProgram d T config

def validRows (mixed : Bool) (d T rank label : PTm 2) (N x : PTm n) :=
  if mixed then mixedInputs d T rank label N x else sameInputs d T label N x

theorem base_room (h : Γ ⊢[PRAAx] a.clocks) :
    Γ ⊢[PRAAx] le two a.b ⋏ le (a.b*a.b) a.level := by
  have t := guards _ _ _ _ _ _ _ h.andE₁.andE₁
  have hb := le_trans (by ipra_le! : Γ ⊢[PRAAx] le two (num 9)) t.andE₁
  exact .andI hb (le_trans (by ipra_pow_le with [hb]) t.andE₂.andE₂.andE₁)

theorem upper_price (h : Γ ⊢[PRAAx] a.clocks) :
    Γ ⊢[PRAAx] le one a.upperDivisor ⋏ le (pw (pw a.b (num 5)) (a.k*a.f)*a.upperAmount)
      (pw a.level (a.k*a.f)*(a.upperDivisor*a.identityAmount)) := by
  have hb := le_trans Common.one_le_two (a.base_room h).andE₁
  exact .andI (pw_one_le (pw_one_le hb _) _)
    (le_congr (.eqRefl _) (by unfold upperAmount upperDivisor; ipra_ring) (le_refl _))

theorem coordinate_costs {mixed : Bool} {d T rank label : PTm 2} {config : PTm 1}
    {N x ℓ W : PTm n}
    (h : Γ ⊢[PRAAx] a.clocks)
    (hl : Γ ⊢[PRAAx] le one ℓ)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ a.comparisonData mixed ℓ W)
    (rows : Γ ⊢[PRAAx] validRows mixed d T rank label N x) :
    Γ ⊢[PRAAx] (baseRates mixed d T rank config).localCosts label N (pw a.b (a.k*a.f)) x
      (a.leftCost mixed ℓ) (W*a.rightCost mixed) := by
  have price := a.upper_price h
  have room := a.base_room h
  have hb := le_trans Common.one_le_two room.andE₁
  cases mixed
  · have t := pw_one_le hb (a.k*a.f)
    have e := pw_one_le hl (two*(a.k*a.f))
    have sr := Rates.sameRows_program d T label config N x _ a.upperDivisor (W*a.upperAmount)
      cfg price.andE₁ rows
    have paid := Rates.localCosts_same t e sr
    have swap : Γ ⊢[PRAAx] pw a.b (a.k*a.f) * pw a.b (a.k*a.f) * (W*a.upperAmount) ≐
        W*(pw a.b (two*(a.k*a.f))*a.upperAmount) := by ipra_pow_eq
    ipra_rw [mul_comm (pw ℓ (two*(a.k*a.f))) a.upperDivisor,swap] at paid using [Rates.subst_localCosts]
    exact paid
  exact Rates.localCosts_mixed room.andE₁ room.andE₂ (Rates.mixedRows_scaled cfg hb price rows)

#print axioms upper_price
#print axioms coordinate_costs

end LeanProofs.IPRA.Analysis.PairedDiscriminants.MomentParameters
