import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeCurve
import IPRADerivations.Algebra.DividedPowers.ShiftedPower

/-! # A square root of minus one in the inert extension at three

The twice-enlarged degree gives both the image of the original
degree-eight root and a generator γ with γ² = X − 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open TerminalJetExponential (inertDegree inert_square)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_three_imaginary (k S N : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one N) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let u := pred q * primePowerInverse p k two
    let F := two*D
    let r := shiftedRelation q p D u
    let X := shiftedParameter q p D S u
    let γ := MonicBasis.basis q F one
    let i := imaginaryLift q F r S γ X (primePowerInverse p k (num 32)) (num 8*k)
    let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
    let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := n))
    let hF := le_trans Common.one_le_two (doubled_degree D hD)
    let hr := shifted_relation_lt q p D u (le_trans Common.one_le_two hq)
    let c : TableContext Γ := ⟨q,F,r,S,N,hq,hF,hr⟩
    constantTable c i ^ 2 = -1 := by
  intro p q D u F r X γ i hq hD hF hr c
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have inv := prime_power_inverse p k two hp hk
    (.impI (not_dvd_num 2 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  have root : Γ ⊢[PRAAx] coeffPower q F r S X (num 8) ≐
      coeffScale q F p (coeffScale q F u (coeffUnit q F r S)) :=
    (coeff_power_congr q F r S (.eqRefl X) inert_three_degree.eqSymm).eqTrans
      (shifted_parameter_power q p D S u hq hD)
  refine three_extension_roots c γ X k rfl hk hn (constant_shifted_square c γ) ?_
  simpa using constant_negative_half_power c X _ 8 3 inv root

#print axioms shifted_three_imaginary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
