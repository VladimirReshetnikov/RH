import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalHigh

/-! # The exceptional row of the ramified branch

The same cleared equation as in higher degrees holds in degree two.
Here its multiplier is −1. Recover the coefficient by halving at
the original modulus, then project to obtain the half weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

def functionalRow (s : CurveBranch) (q p D R S P y j H : PTm n) :=
  le (s.firstDegree p) j ⟶ clearedLinear q p D R S j (slopeTarget q p D R S (s.period p) y j)
    (s.localRatio q p D R S P j) H
ipra_subst functionalRow [CurveBranch.subst_firstDegree,subst_clearedLinear,subst_slopeTarget,
  CurveBranch.subst_period,CurveBranch.subst_localRatio]

theorem functional_quadratic (p d D I R S U V P y C X H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hj : Γ ⊢[PRAAx] lt two (succ d))
    (read : Γ ⊢[PRAAx] scalarVector p I one H ≐ entry (CurveBranch.ramified.rawSeries p I d C X) two)
    (eq : Γ ⊢[PRAAx] functionalRow .ramified (pw p (d+d)) p D R S P y two H) :
    Γ ⊢[PRAAx] slopeRemainder .ramified (pw p (d+d)) p D I R S V d y C X two := by
  let q := pw p (d+d)
  let m := CurveBranch.ramified.period p
  let B := slopeTarget q p D R S m y two
  let A := generatorPower q D R S (p+one)
  let c := inst2 derivativeWeight two p
  let Z := scalarVector q D c (monicMul q D R S A H)
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two dim.andE₁
  have red := slope_target_reduced q p D R S m y two pos
  have hZ : Γ ⊢[PRAAx] scalarVector q D one Z ≐ Z := by
    unfold Z
    ipra_rw [scalar_vector_multiply _ _ _ _ _ pos,one_mul] using [subst_scalarVector]
  have twice := (ramified_ratio_double q p D R S P B Z hq hD dim.andE₂.andE₁ red hZ).mp
    (eq.impE (le_refl two))
  have oddq := odd_power p (d+d) odd
  have sol := (coeff_half_scaled q D R S c A H B pos hD oddq twice).eqTrans red
  refine slope_result p d D I R S U V two B _ (scalarVector q D (halfUnit q) H) hp wide packet
    (le_refl _) (Common.le_of_lt_succ hj) red sol ?_
  exact (project_half _ _ _ _ _ _ _ _ _ packet odd oddq).eqTrans
    ((scalar_right_congr _ _ _ read).eqTrans (raw_series_two p I d C X hj).eqSymm)

#print axioms functional_quadratic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
