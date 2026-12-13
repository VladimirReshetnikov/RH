import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleBalanceChoice

/-! Use the canonical rounded shifts and allow an arbitrary prime-integral scalar on the word. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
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

def weighted (p D d J Z m w : PTm n) :=
  multiply w (shiftedFraction p (scaleDebit p D d m) (scaleCredit p D d m) J Z m)
ipra_subst weighted [subst_multiply,subst_shiftedFraction,subst_scaleDebit,subst_scaleCredit]

theorem scalar_integral (p c w t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] integral p w)
    (ht : Γ ⊢[PRAAx] integral p (multiply c t)) :
    Γ ⊢[PRAAx] integral p (multiply c (multiply w t)) := by
  refine integral_congr _ ?_ (integral_multiply _ _ _ hp hw ht)
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  exact (multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans
    (multiply_associative _ _ _)

theorem weighted_integral (a : FamilyNetwork n) (H b D I C d J T m R j w : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D)
    (sc : Γ ⊢[PRAAx] scales a.p D I C) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (valid : Γ ⊢[PRAAx] validPicks a.p a.Q a.r b a.degree J T m)
    (room : Γ ⊢[PRAAx] le (wordDegree a.p J T m a.edges + totalDegree R (slotCount a.Q b)) d)
    (target : Γ ⊢[PRAAx] wordIndex a.p J T m + substitutedExponent R (succ d) (slotCount a.Q b) ≐ j)
    (hw : Γ ⊢[PRAAx] integral a.p w) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (weighted a.p D d J (factorValues a H b d J T m) m w)) :=
  scalar_integral _ _ _ _ hp hw
    (word_integral a H b D I C d J T m R j _ _ hp hI sc hb perm lim valid room target
      (scale_room _ _ _ _ _ sc.andE₁))

#print axioms scalar_integral
#print axioms weighted_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
