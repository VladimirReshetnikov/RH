import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeResult
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalBranches
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeTests

/-! # Recovering the coefficient above the quadratic term

The ratio is nilpotent in each of these degrees. Below the first
positive representative in the inert branch, both tables vanish
and no functional equation is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open ModularArithmetic (halfUnit subst_halfUnit odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slopeRemainder (s : CurveBranch) (q p D I R S V d y C X j : PTm n) :=
  slopeResult q p D I R S V j (slopeTarget q p D R S (s.period p) y j)
    (entry (s.reducedSeries p I zero zero d C X) j)
ipra_subst slopeRemainder [subst_slopeResult,subst_slopeTarget,CurveBranch.subst_period,
  subst_entry,CurveBranch.subst_reducedSeries]

theorem functional_high (s : CurveBranch) (p d D I R S U V P y C X j H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (z : Γ ⊢[PRAAx] s.parameterZero p I P)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (high : Γ ⊢[PRAAx] lt two j)
    (read : Γ ⊢[PRAAx] scalarVector p I one H ≐ entry (s.rawSeries p I d C X) j)
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] clearedLinear q p D R S j (slopeTarget q p D R S (s.period p) y j)
        (s.localRatio q p D R S P j) H) :
    Γ ⊢[PRAAx] slopeRemainder s (pw p (d+d)) p D I R S V d y C X j := by
  let q := pw p (d+d)
  have vanish := local_ratio_zero s q p D I R S U V P j packet z high
  have red := slope_target_reduced q p D R S (s.period p) y j
    (le_trans Common.one_le_two packet.andE₂.andE₁)
  have answer := slope_result_of_linear _ _ _ _ _ _ _ _ _ _ _ H hp wide packet (le_of_lt high)
    (Common.le_of_lt_succ hj) red vanish eq
  exact .andI answer.andE₁ (answer.andE₂.eqTrans (read.eqTrans
    (raw_series_high s p I d C X j (le_trans Common.one_le_two packet.andE₁) hj high).eqSymm))

theorem functional_inert_low (p d D I R S U V y C X j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (lo : Γ ⊢[PRAAx] le two j) (hi : Γ ⊢[PRAAx] le j p) :
    Γ ⊢[PRAAx] slopeRemainder .inert (pw p (d+d)) p D I R S V d y C X j := by
  let q := pw p (d+d)
  have hq := le_trans Common.one_le_two packet.andE₂.andE₁
  have red := slope_target_reduced q p D R S (CurveBranch.inert.period p) y j hq
  have hI := packet.andE₂.andE₂.andE₂.andE₁
  have low := inert_initial p I zero zero d C X j hp hI
    (pw_one_le (le_trans Common.one_le_two packet.andE₁) I) hj hi
  refine slope_result _ _ _ _ _ _ _ _ _ _ _ (digitRows q D zero) hp wide packet lo
    (Common.le_of_lt_succ hj) red ?_ ?_
  · refine (scalar_right_congr _ _ _ (empty_product _ _ _ _ _)).eqTrans ?_
    exact (scalar_zero_vec _ _ _).eqTrans
      (inert_slope_low q p D R S y j hp hq (le_trans Common.one_le_two lo) hi).eqSymm
  · exact (project_zero p q D I packet.andE₂.andE₂.andE₂.andE₂.andE₁).eqTrans low.eqSymm

#print axioms functional_high
#print axioms functional_inert_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
