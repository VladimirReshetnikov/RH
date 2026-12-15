import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridSeries
import IPRADerivations.Algebra.FiniteSeries.RationalInput
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticPower

/-! # The five-coordinate rational input to the network at three

Use the same rational series at every precision. The other four
coordinates of each input coefficient vanish before applying the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_grid_prefix (k d : PTm n) :
    let p : PTm n := num 3
    let H : PTm n := num 5
    let q := pw p k
    let R := weightedRoot q one one
    let X := coeffUnit q H R zero
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    Γ ⊢[PRAAx] scaledPrefix p k H R zero X (succ d) Y
      (scaledRationalSeries p k H R zero X d Y) := by
  intro p H q R X Y
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  exact Analysis.RationalQuadraticExponential.series_prefix p k H R zero X d (integerTheta 56 septicLinear d)
    (pairT (num 6) zero) _ hp (le_refl _) (.eqRefl _)

theorem three_grid_input (k d i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] le i d) :
    let p : PTm n := num 3
    let H : PTm n := num 5
    let q := pw p k
    let R := weightedRoot q one one
    let X := coeffUnit q H R zero
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    Γ ⊢[PRAAx] clearedTable p k (pw p i) H (entry (rationalInput H d Y) i)
      (entry (scaledRationalSeries p k H R zero X d Y) i) := by
  intro p H q R X Y
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  have hm : Γ ⊢[PRAAx] le one H := num_le (a := 1) (b := 5) (by decide)
  have hr := weighted_root_lt q one H one (le_trans Common.one_le_two hq) hm
  refine cleared_rational_input p k H R zero d Y _ i hp hq hm hr
    (MonicBasis.unit_basis q H R zero hq hm hr) (fun _ _ => rfl) hi ?_
  exact three_grid_prefix k d

#print axioms three_grid_prefix
#print axioms three_grid_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
