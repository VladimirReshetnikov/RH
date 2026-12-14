import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComputedRows

/-! # The computed correction from the two functional equations

The divisibility checks follow from the same coefficient identities
that compute the projection of the entire correction table. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

theorem checks_of_remainders (s : CurveBranch) (q p D I R S V d y C X : PTm n)
    (rows : Γ ⊢[PRAAx] slopeRemainders s q p D I R S V d y C X) :
    Γ ⊢[PRAAx] slopeChecks q p D R S d (s.period p) y := by
  unfold slopeChecks
  ipra_enter [hi,hj] with [rows] using [subst_slopeRemainders,subst_slopeDivisible,
    subst_slopeTarget,CurveBranch.subst_period]
  ipra_scope j sh Δ
  ipra_specialize rows at j as result with [hi,hj] using [slopeRemainders,subst_slopeRemainder]
  exact result.andE₁

theorem table_of_remainders (s : CurveBranch) (q p D I R S U V d y C X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (rows : Γ ⊢[PRAAx] slopeRemainders s q p D I R S V d y C X) :
    Γ ⊢[PRAAx] projectedTable slopeProgram p I d (slopeCode q p D R S V (s.period p) y)
      (s.reducedSeries p I zero zero d C X) := by
  unfold projectedTable
  ipra_enter [hi] with [hp,packet,rows] using [subst_slopeRemainders,subst_prime,
    subst_parameterPacket,subst_scalarVector,subst_inst2,subst_slopeCode,CurveBranch.subst_period,
    subst_entry,CurveBranch.subst_reducedSeries]
  ipra_scope j sh Δ shifting [q,p,D,I,R,S,V,d,y,C,X]
  have low := slope_program_order (Γ := Δ) q' p' D' R' S' V' (s.period p') y'
  ipra_cases (lt_or_le j two) as [early,hj] with [hp,packet,hi,low,rows]
  · ipra_specialize low at j as van with [early] using [correctionOrder,subst_inst2,subst_coeffZero]
    have zero' := reduced_initial s p' I' zero zero d' C' X' j hp packet.andE₂.andE₂.andE₂.andE₁
      (pw_one_le (le_trans Common.one_le_two packet.andE₁) I') hi early
    exact (scalar_right_congr _ _ _ van).eqTrans
      ((project_zero p' q' D' I' packet.andE₂.andE₂.andE₂.andE₂.andE₁).eqTrans zero'.eqSymm)
  · ipra_specialize rows at j as result with [hi,hj] using [slopeRemainders,subst_slopeRemainder]
    exact (scalar_right_congr _ _ _ (slope_program_high _ _ _ _ _ _ _ _ _ hj)).eqTrans result.andE₂

def functionalData (s : CurveBranch) (p d D I R S P a h C Y W T : PTm n) :=
  let q := pw p (d+d)
  s.parameterZero p I P ⋏ parameterEquation q D I R S d Y W (pw p s.step) ⋏
    functionalRows s q p D R S P (slopeData p (d+d) D R S d a h) d
      (functionalSource s q p D I R S d C Y T)

theorem functional_data (s : CurveBranch) (p d D I R S U V P a h C Y W T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (guard : Γ ⊢[PRAAx] s.guard p)
    (data : Γ ⊢[PRAAx] functionalData s p d D I R S P a h C Y W T) :
    Γ ⊢[PRAAx] slopeTests p d D R S a h (s.period p) ⋏
      projectedTable slopeProgram p I d (correctionData p d D R S V a h (s.period p))
        (s.reducedSeries p I zero zero d (scalarVector p I one C) (unit (monicPacket p I zero zero))) := by
  have read := functional_source_projection s _ _ _ _ _ _ _ _ _ C _ _ T hp packet data.andE₂.andE₁
  have rows := functional_remainders s _ _ _ _ _ _ _ _ _ _ _ _ _ hp wide packet guard data.andE₁
    read data.andE₂.andE₂
  exact .andI (checks_of_remainders s _ _ _ _ _ _ _ _ _ _ _ rows)
    (table_of_remainders s _ _ _ _ _ _ _ _ _ _ _ _ hp packet rows)

#print axioms checks_of_remainders
#print axioms table_of_remainders
#print axioms functional_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
