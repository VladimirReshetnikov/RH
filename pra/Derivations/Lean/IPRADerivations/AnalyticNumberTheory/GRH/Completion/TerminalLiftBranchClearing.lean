import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianLevelScalarClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchScalar

/-! # Signed normalization at the selected level

The inverse character at the distinguished places contributes the
conjugate prime factor in the denominator. Clearing it leaves one power
of each sign for every pair in the allowance. Choosing the other sign
conjugates the whole scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.IntervalBranch (of_lt of_le)
open GaussianLevelScalar (scalar_clear paired_powers scalar_conjugate point_integer)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalHorner (ofGaussian ofGaussian_congr qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)}

theorem primeFactor_conjugate (N : PTm 1) :
    Γ ⊢[PRAAx] point (ofGaussian (primeFactor N zero) one) ≐
      ofGaussian (primeFactor N one) one := by
  unfold primeFactor
  exact ipra_chain [point_congr (ofGaussian_congr (of_lt _ _ (le_refl one)) (.eqRefl _)),
    point_integer _ _,← ofGaussian_congr (of_le _ _ (le_refl one)) (.eqRefl _)]

variable (s : Inputs) (x t I : PTm 1) {w : PTm 1}

theorem branchScalar_clear (ε : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I) :
    let N := level s x t I
    Γ ⊢[PRAAx] qmul (branchScalar s x t I ε)
        (power (point (ofGaussian (primeFactor N ε) one)) (degree s x t)) ≐
      naturalPoint (pw N (quo (allowance s x t) two)) :=
  scalar_clear _ _ (primeFactor_norm s x t I ε orig cert)
    (le_trans Common.one_le_two (prime_of_test cert.andE₂.andE₂.andE₁).andE₁)

theorem branchScalar_paired (ε : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I) :
    let N := level s x t I
    let v := quo (allowance s x t) two
    Γ ⊢[PRAAx] qmul (branchScalar s x t I ε)
        (power (point (ofGaussian (primeFactor N ε) one)) (degree s x t)) ≐
      qmul (power (ofGaussian (primeFactor N zero) one) v)
        (power (ofGaussian (primeFactor N one) one) v) := by
  intro N v
  have hn := le_trans Common.one_le_two (prime_of_test cert.andE₂.andE₂.andE₁).andE₁
  exact ipra_chain [branchScalar_clear s x t I ε orig cert,
    ← paired_powers v (primeFactor_norm s x t I zero orig cert) hn,
    qmul_congr (.eqRefl _) (congrAp2 powerF (.eqRefl _) (primeFactor_conjugate N))]

theorem branchScalar_conjugate
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I) :
    Γ ⊢[PRAAx] point (branchScalar s x t I zero) ≐ branchScalar s x t I one :=
  scalar_conjugate _ _ (primeFactor_norm s x t I zero orig cert)
    (primeFactor_norm s x t I one orig cert)
    (le_trans Common.one_le_two (prime_of_test cert.andE₂.andE₂.andE₁).andE₁)
    (primeFactor_conjugate _)

#print axioms primeFactor_conjugate
#print axioms branchScalar_clear
#print axioms branchScalar_paired
#print axioms branchScalar_conjugate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
