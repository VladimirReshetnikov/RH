import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductPrefactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeSelected

/-! Apply the actual slot allowance to each term of the exponential after transposed substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1830000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def wordFraction (H b d J T m u v : PTm n) :=
  shiftedFraction a.p u v J (factorValues a H b d J T m) m

/-- Only the last address of each power is used for divisibility. The degree bound
and target index account for all occurrences, including the prefactor. -/
theorem word_integral (H b D I C d J T m R j u v : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D)
    (sc : Γ ⊢[PRAAx] scales a.p D I C) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (valid : Γ ⊢[PRAAx] validPicks a.p a.Q a.r b a.degree J T m)
    (room : Γ ⊢[PRAAx] le (wordDegree a.p J T m a.edges + totalDegree R (slotCount a.Q b)) d)
    (target : Γ ⊢[PRAAx] wordIndex a.p J T m + substitutedExponent R (succ d) (slotCount a.Q b) ≐ j)
    (budget : Γ ⊢[PRAAx] scaleRoom a.p (pw a.p a.J) D d m u v) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (wordFraction a H b d J T m u v)) := by
  let N := slotCount a.Q b
  let P := gradesAt a b I
  let Z := factorValues a H b d J T m
  let A := factorGrades a.p J T m d N P
  let W := pw a.p a.J
  have hW := pw_one_le (le_trans Common.one_le_two hp.andE₁) a.J
  ipra_cases (eq_or_ne (wordProduct a.p J Z m) zero) as [z,live]
    with [hp,hI,sc,hb,perm,lim,valid,room,target,budget,hW]
  · exact integral_multiply _ _ _ hp
      (integral_normalize _ _ _ hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁))
      (shifted_zero a.p u v J Z m hp z)
  have fee := price_at_target a H b I d J T m R j room target live
  have rows := selected_equations a H b D I d J T m hp hI hb perm lim valid
    (le_trans (le_add_right _ _) room)
  exact shifted_integral a.p W D I C d (coefficientCharge a b I d j) J A Z m
    (TerminalJetChain.charge P R N) u v hp hW hI sc fee budget rows

#print axioms word_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
