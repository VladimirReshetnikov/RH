import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeFilter

/-! Extract one coefficient of a weighted product. The test enforces the degree bound before any use of the graded formula. -/

set_option autoImplicit false
set_option maxHeartbeats 1670000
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
open RationalGaussianEmbedding (scalarZero)
open TerminalJetExponential (multiply_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def filtered (p D d N j E X J T m R w : PTm n) :=
  onTarget d (wordDegree p J T m E + totalDegree R N)
    j (wordIndex p J T m + substitutedExponent R (succ d) N)
    (weighted p D d J (mapBlocks atomValue p J T m X) m w)
ipra_subst filtered [subst_onTarget,subst_wordDegree,totalDegree,subst_wordIndex,
  substitutedExponent,subst_pairT,subst_weighted,subst_mapBlocks]

def networkDataAt (a : FamilyNetwork n) (H b d : PTm n) :=
  valueData a.p a.degree a.S H (transposeInput a H (tariffsAt a b) b) d a.Q b a.m a.edges a.forward

theorem filter_integral (a : FamilyNetwork n) (H b D I C d j J T m R w : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D)
    (sc : Γ ⊢[PRAAx] scales a.p D I C) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (valid : Γ ⊢[PRAAx] validPicks a.p a.Q a.r b a.degree J T m)
    (hw : Γ ⊢[PRAAx] integral a.p w) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (filtered a.p D d (slotCount a.Q b) j a.edges (networkDataAt a H b d) J T m R w)) := by
  let N := slotCount a.Q b
  let c := natCode (pw a.p (needed a b D I d j))
  have hz : Γ ⊢[PRAAx] integral a.p (multiply c scalarZero) :=
    integral_congr _ (multiply_zero_right _) (integral_normalize _ _ _ hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁))
  unfold filtered
  ipra_by_cases h : le (wordDegree a.p J T m a.edges + totalDegree R N) d with *
  · ipra_by_cases e : wordIndex a.p J T m + substitutedExponent R (succ d) N ≐ j with *
    · refine integral_congr _ (multiply_congr (.eqRefl _) (onTarget_hit _ _ _ _ _ h e)) ?_
      exact weighted_integral a H b D I C d J T m R j w hp hI sc hb perm lim valid h e hw
    exact integral_congr _ (multiply_congr (.eqRefl _) (onTarget_index_miss _ _ _ _ _ e)) hz
  exact integral_congr _ (multiply_congr (.eqRefl _) (onTarget_degree_miss _ _ _ _ _ h)) hz

#print axioms filter_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
