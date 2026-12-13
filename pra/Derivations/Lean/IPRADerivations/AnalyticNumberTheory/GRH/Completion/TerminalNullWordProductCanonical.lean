import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleOptimal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralAbsorb

/-! Absorb the exact surplus of any admissible shift into an integral coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (gradesAt transposeInput tariffsAt)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (scales divisor_positive)
open RationalIntegerNormalization (subst_normalize)
open TerminalFillingKronecker (substitutedExponent)
open ReplayLinear (needed)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extraPower (p D d m u v : PTm n) :=
  monus (scaleCredit p D d m + u) (scaleDebit p D d m + v)
ipra_subst extraPower [subst_scaleCredit,subst_scaleDebit]

def adjustWeight (p D d m u v w : PTm n) :=
  multiply w (natCode (pw p (extraPower p D d m u v)))
ipra_subst adjustWeight [subst_multiply,GaussianRationalSyntheticBounds.subst_natCode,subst_extraPower]

theorem adjusted_integral (p D d m u v w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] integral p w) :
    Γ ⊢[PRAAx] integral p (adjustWeight p D d m u v w) :=
  integral_multiply _ _ _ hp hw
    (integral_normalize _ _ _ hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁))

theorem weighted_canonical (p W D d J Z m u v w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] scaleRoom p W D d m u v) :
    Γ ⊢[PRAAx] multiply w (shiftedFraction p u v J Z m) ≐
      weighted p D d J Z m (adjustWeight p D d m u v w) := by
  have bound := scale_optimal _ _ _ _ _ _ _ hW hD room
  unfold weighted adjustWeight
  refine Prf.eqTrans ?_ (multiply_associative _ _ _).eqSymm
  refine multiply_congr (.eqRefl _) (shifted_fraction_absorb _ _ _ _ _ _ _ _ _ hp ?_)
  unfold extraPower
  ipra_lc natEq (eq_add_of_le bound)

#print axioms adjusted_integral
#print axioms weighted_canonical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
