import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedOmegaResidue

/-! # The divided coefficient table for the inverse velocity

Divide just the entry at I by p, digit by digit. Only indices below
d are used in a product with an Euler derivative at precision d+1.
Thus the input test is needed exactly when I+1 ≤ d. -/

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
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def omegaDigitsBody : PTm 2 :=
  let p := fstT (fstT (var 1))
  let D := sndT (fstT (var 1))
  let I := fstT (sndT (var 1))
  let W := sndT (sndT (var 1))
  select (eqb (var 0) I) (entry W (var 0)) (quotientVector p D (entry W I))

def omegaDigits (p D I d W : PTm n) :=
  sequence omegaDigitsBody d (pairT (pairT p D) (pairT I W))
ipra_subst omegaDigits [subst_sequence]

theorem omega_digits_at (p D I d W i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (omegaDigits p D I d W) i ≐
      select (eqb i I) (entry W i) (quotientVector p D (entry W I)) := by
  refine (sequence_decode omegaDigitsBody hi).eqTrans ?_
  ipra_eval [omegaDigitsBody,subst_select,subst_eqb,subst_entry,subst_quotientVector]

theorem omega_digits_row (q p D I d W s : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hI : Γ ⊢[PRAAx] le one I)
    (exception : Γ ⊢[PRAAx] lt I d ⟶ scalarVector p D one (entry W I) ≐ digitRows p D zero)
    (live : Γ ⊢[PRAAx] lt (s*I) d) :
    Γ ⊢[PRAAx] scalarVector q D (pw p (eqb s one)) (entry (omegaDigits p D I d W) (s*I)) ≐
      scalarVector q D one (entry W (s*I)) := by
  refine (scalar_right_congr _ _ _ (omega_digits_at p D I d W _ live)).eqTrans ?_
  ipra_cases (eq_or_ne s one) as [hit,miss] with [hp,hI,exception,live]
  · have eq := (congrMul hit (.eqRefl I)).eqTrans (one_mul _)
    have test := exception.impE (lt_congr eq (.eqRefl _) live)
    ipra_rw [eqb_of_eq hit,Common.pw_one,select_one _ _ _ (eqb_of_eq eq),eq]
      using [subst_scalarVector,pw,subst_entry]
    exact exact_digit_quotient _ _ _ _ hp test
  · have ne : neg (s ≐ one) :: Γ ⊢[PRAAx] neg (s*I ≐ I) := by
      refine .impI (miss.wk.impE (Common.mul_cancel_eq (Common.pos_of_one_le hI.wk) ?_))
      exact (mul_comm _ _).eqTrans (Prf.hyp0.eqTrans (Common.mul_one_right _).eqSymm)
    ipra_rw [eqb_of_ne miss,pw_zero,select_zero _ _ _ (eqb_of_ne ne)]
      using [subst_scalarVector,pw]

#print axioms omega_digits_at
#print axioms omega_digits_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
