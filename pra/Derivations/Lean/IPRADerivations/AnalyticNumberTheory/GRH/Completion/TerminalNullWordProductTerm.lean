import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductBody

/-! Read the two local hypotheses for a word and check the coefficient of that record at the prescribed scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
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

def recordValid (p Q r b F z : PTm n) :=
  validPicks p Q r b F (recJ z) (recT z) (recLen z) ⋏ integral p (recWeight z)
ipra_subst recordValid [subst_validPicks,subst_recJ,subst_recT,subst_recLen,subst_integral,subst_recWeight]

def validWords (p Q r b F V L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    recordValid (Syn.shift p) (Syn.shift Q) (Syn.shift r) (Syn.shift b) (Syn.shift F)
      (entry (Syn.shift V) (var 0)))
ipra_subst validWords [Syn.subst_shift,Syn.shift_subst,subst_recordValid,subst_entry]

theorem valid_word_at (p Q r b F V L i : PTm n)
    (h : Γ ⊢[PRAAx] validWords p Q r b F V L) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] recordValid p Q r b F (entry V i) := by
  ipra_elim h at i with [hi] using [validWords,subst_recordValid,subst_entry]

variable (a : FamilyNetwork n)

def wordInput (H b D d j V : PTm n) :=
  wordData a.p D d (slotCount a.Q b) j a.edges (networkDataAt a H b d) V

def wordSum (H b D d j V L : PTm n) :=
  RationalFiniteSum.sum wordBody L (wordInput a H b D d j V)

theorem word_integral_at (H b D I C d j V i : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D)
    (sc : Γ ⊢[PRAAx] scales a.p D I C) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (valid : Γ ⊢[PRAAx] recordValid a.p a.Q a.r b a.degree (entry V i)) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (inst2 wordBody i (wordInput a H b D d j V))) := by
  let z := entry V i
  refine integral_congr _ (multiply_congr (.eqRefl _) (word_body_at _ _ _ _ _ _ _ _ _)) ?_
  exact filter_integral a H b D I C d j (recJ z) (recT z) (recLen z) (recR z) (recWeight z)
    hp hI sc hb perm lim valid.andE₁ valid.andE₂

#print axioms valid_word_at
#print axioms word_integral_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
