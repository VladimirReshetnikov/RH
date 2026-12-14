import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLogRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalData

/-! # The selected logarithmic table determines all inert remainders

Only rows above p need a derivative comparison. The filter forces
the earlier coefficients to vanish, including the quadratic row. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

def logRows (q p D R S y d H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶ lt (Syn.shift p) (var 0) ⟶
    logRow (Syn.shift q) (Syn.shift p) (Syn.shift D) (Syn.shift R) (Syn.shift S)
      (Syn.shift y) (var 0) (entry (Syn.shift H) (var 0)))
ipra_subst logRows [subst_logRow,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem log_row_remainder (p d D I R S U V y C X j A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (lo : Γ ⊢[PRAAx] le two j)
    (read : Γ ⊢[PRAAx] scalarVector p I one A ≐ entry (CurveBranch.inert.rawSeries p I d C X) j)
    (eq : Γ ⊢[PRAAx] lt p j ⟶ logRow (pw p (d+d)) p D R S y j A) :
    Γ ⊢[PRAAx] slopeRemainder .inert (pw p (d+d)) p D I R S V d y C X j := by
  ipra_cases (lt_or_le p j) as [high,small] with [hp,wide,packet,h₃,hj,lo,read,eq]
  · have red := raw_series_high .inert p I d C X j (le_trans Common.one_le_two packet.andE₁)
      hj (lt_of_le_of_lt hp.andE₁ high)
    exact log_row_result p d D I R S U V y j A _ hp wide packet h₃ lo
      (Common.le_of_lt_succ hj) (eq.impE high) (read.eqTrans red.eqSymm)
  · exact functional_inert_low _ _ _ _ _ _ _ _ _ _ _ _ hp wide packet hj lo small

theorem log_remainders (p d D I R S U V y C X H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (read : Γ ⊢[PRAAx] projectJet p I (succ d) H ≐ CurveBranch.inert.rawSeries p I d C X)
    (eq : Γ ⊢[PRAAx] logRows (pw p (d+d)) p D R S y d H) :
    Γ ⊢[PRAAx] slopeRemainders .inert (pw p (d+d)) p D I R S V d y C X := by
  unfold slopeRemainders
  ipra_enter [hj,lo] with [hp,wide,packet,h₃,read,eq] using [subst_prime,subst_parameterPacket,
    subst_projectJet,CurveBranch.subst_rawSeries,subst_logRows,subst_slopeRemainder,pw]
  ipra_scope j sh Δ shifting [p,I,d,H]
  ipra_specialize eq at j as row with [hj] using [logRows,subst_logRow,subst_entry]
  exact log_row_remainder _ _ _ _ _ _ _ _ _ _ _ _ (entry H' j) hp wide packet h₃ hj lo
    ((project_jet_at p' I' (succ d') H' j hj).eqSymm.eqTrans (entry_congr read (.eqRefl j))) row

#print axioms log_row_remainder
#print axioms log_remainders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
