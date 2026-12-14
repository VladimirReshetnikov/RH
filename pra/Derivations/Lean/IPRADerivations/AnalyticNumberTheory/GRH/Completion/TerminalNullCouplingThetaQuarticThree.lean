import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedThree
import IPRADerivations.Algebra.DividedPowers.FifthWitness

/-! # A fifth root at three in the degree-32 extension

For every positive precision k, compute W with W⁵ = 1, the
five-term sum zero and 1 − W a unit. The original X still
satisfies 2X⁸ = −3. All three tests are coefficient equations
in the same monic presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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
open ModularArithmetic (primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quartic_three_fifth (k s t : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let J := two*D
    let F := two*J
    let u := pred q * primePowerInverse p k two
    let T := quarticRelation q p D s u
    let X := quarticParameter q p D s t u
    let Y := doubleParameter q J T t
    let Z := MonicBasis.basis q F one
    let W := fifthWitness q F T t X Y Z (primePowerInverse p k (num 32)) (num 8*k)
    Γ ⊢[PRAAx] fifthTests q F T t W (primePowerInverse p k (num 5)) := by
  intro p q D J F u T X Y Z W
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw hk)
  have hD : Γ ⊢[PRAAx] le two D := inert_three_width
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have hF := le_trans Common.one_le_two (doubled_degree J (le_trans Common.one_le_two hJ))
  have hT : Γ ⊢[PRAAx] lt T (pw q F) := double_relation_lt _ _ _ (le_trans Common.one_le_two hq)
  let c : TableContext Γ := ⟨q,F,T,t,one,hq,hF,hT⟩
  have odd : Γ ⊢[PRAAx] rem q two ≐ one := ModularArithmetic.odd_power p k
    (div_mod_unique (z := succ two) (q := one) (r := one) (K' := one)
      (by ipra_ring) (le_refl two)).andE₂
  have inv := prime_power_inverse p k two hp hk
    (.impI (not_dvd_num 2 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  have root : Γ ⊢[PRAAx] coeffPower q F T t X (num 8) ≐
      coeffScale q F p (coeffScale q F u (coeffUnit q F T t)) :=
    (coeff_power_congr q F T t (.eqRefl X) inert_three_degree.eqSymm).eqTrans
      (quartic_parameter_power q p D s t u hq hD)
  have nil := coeff_parameter_nilpotent p k F T t X (num 8) _ hq hF hT root
  refine fifth_witness c X Y Z _ _ _ (le_refl _) odd
    (prime_power_inverse p k (num 32) hp hk
      (.impI (not_dvd_num 32 3 (by decide) (by decide) (.eqRefl _) .hyp0)))
    (prime_power_inverse p k (num 5) hp hk
      (.impI (not_dvd_num 5 3 (by decide) (by decide) (.eqRefl _) .hyp0)))
    nil ?_ (constant_shifted_square c Y) (constant_shifted_square c Z)
  simpa using constant_negative_half_power c X _ 8 3 inv root

#print axioms quartic_three_fifth

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
