import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogRemainders

/-! # Both inert correction tests from one finite logarithm

The projected table and the derivative comparisons suffice.
When the table is given as a leading term plus a multiple of
the generator power, the parameter equation supplies its projection. -/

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
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_data (p d D I R S U V a h C X H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (read : Γ ⊢[PRAAx] projectJet p I (succ d) H ≐ CurveBranch.inert.rawSeries p I d C X)
    (eq : let y := slopeData p (d+d) D R S d a h
      Γ ⊢[PRAAx] logRows (pw p (d+d)) p D R S y d H) :
    let s := CurveBranch.inert
    Γ ⊢[PRAAx] slopeTests p d D R S a h (s.period p) ⋏
      projectedTable slopeProgram p I d (correctionData p d D R S V a h (s.period p))
        (s.reducedSeries p I zero zero d C X) := by
  have rows := log_remainders _ _ _ _ _ _ _ _ _ _ _ _ hp wide packet h₃ read eq
  exact .andI (checks_of_remainders .inert _ _ _ _ _ _ _ _ _ _ _ rows)
    (table_of_remainders .inert _ _ _ _ _ _ _ _ _ _ _ _ hp packet rows)

theorem log_data_of_source (p d D I R S U V a h C Y W T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (par : Γ ⊢[PRAAx] parameterEquation (pw p (d+d)) D I R S d Y W (pw p two))
    (eq : let q := pw p (d+d)
      let y := slopeData p (d+d) D R S d a h
      Γ ⊢[PRAAx] logRows q p D R S y d (functionalSource .inert q p D I R S d C Y T)) :
    let s := CurveBranch.inert
    Γ ⊢[PRAAx] slopeTests p d D R S a h (s.period p) ⋏
      projectedTable slopeProgram p I d (correctionData p d D R S V a h (s.period p))
        (s.reducedSeries p I zero zero d (scalarVector p I one C) (unit (monicPacket p I zero zero))) :=
  log_data p d D I R S U V a h _ _ _ hp wide packet h₃
    (functional_source_projection .inert _ _ _ _ _ _ _ _ _ C _ W T hp packet par) eq

#print axioms log_data
#print axioms log_data_of_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
