import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOmegaDigits
import IPRADerivations.Algebra.FiniteSeries.LogDifferentialLaw

/-! # The divided table reconstructs every contributing coefficient

Convert the period to p²−1 before specializing the indexed
coefficient rule. The input test supplies the exceptional case
only when the index lies below the top degree. -/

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
open TerminalJetExponential (inertDegree inert_square)
open TerminalRowMultiplicity (digitRows)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_period_value (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] inertDegree p ≐ pred (pw p two) :=
  (pred_succ _).eqSymm.eqTrans (congrPred ((inert_square p hp).eqTrans (Common.pw_two p).eqSymm))

theorem omega_digits_law (p h D I d W : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hI : Γ ⊢[PRAAx] le one I)
    (period : Γ ⊢[PRAAx] I ≐ pred (pw p two))
    (exception : Γ ⊢[PRAAx] lt I d ⟶ scalarVector p D one (entry W I) ≐ digitRows p D zero) :
    Γ ⊢[PRAAx] logDifferentialLaw p h D d W (omegaDigits p D I d W) := by
  unfold logDifferentialLaw
  ipra_enter [live] with [hp,hI,period,exception] using [subst_scalarVector,subst_entry,
    subst_digitRows,subst_omegaDigits,subst_coeffScale,subst_eqb,pw]
  ipra_scope s sh Δ shifting [p,h,D,I,d,W]
  have index := congrMul (.eqRefl s) period
  have row := omega_digits_row (pw p' h') p' D' I' d' W' s hp hI exception
    (lt_congr index.eqSymm (.eqRefl _) live)
  exact (scalar_right_congr _ _ _ (entry_congr (.eqRefl _) index.eqSymm)).eqTrans
    (row.eqTrans (scalar_right_congr _ _ _ (entry_congr (.eqRefl _) index)))

theorem projected_omega_law (p d D R S U V a C E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (inertDegree p) R S U V)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (inertDegree p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : Γ ⊢[PRAAx] curveInputTest p d D (inertDegree p) R S a C) :
    let q := pw p (d+d)
    let I := inertDegree p
    let W := projectedOmega q D I R S d a E
    Γ ⊢[PRAAx] logDifferentialLaw p (d+d) D d W (omegaDigits p D I d W) := by
  refine omega_digits_law _ _ _ _ _ _ (le_trans Common.one_le_two packet.andE₁)
    packet.andE₂.andE₂.andE₂.andE₁ (inert_period_value p hp) (.impI ?_)
  exact projected_omega_residue p d D R S U V a C E hp.wk packet.wk
    (le_congr (inert_square p hp.wk) (.eqRefl _) Prf.hyp0) he.wk change.wk test.wk

#print axioms inert_period_value
#print axioms omega_digits_law
#print axioms projected_omega_law

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
