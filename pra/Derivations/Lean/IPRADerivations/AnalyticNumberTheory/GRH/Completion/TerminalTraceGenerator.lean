import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceDual

/-! Use one ordered list of primitive-generator images for the
modulus and for every value. A value packet contains its denominator
and the images of that denominator times the value. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceGenerator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticDivision (qone)
open RationalArithmetic (negative)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open TerminalIndexedColumn (first equal)
open TerminalTraceRecovery (trace signed nonsingular moments modulus polynomial)
open TerminalTraceSamples (samples)
open TerminalTraceClock (comparison)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pureBody : PTm 2 := pairT (entry (var 1) (var 0)) qone
def pure (A m : PTm n) := sequence pureBody m A

def labelBody : PTm 2 :=
  pairT (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))
def labels (A U m : PTm n) := sequence labelBody m (pairT A (sndT U))

def powers (A m : PTm n) := samples (pure A m) m (m+m)
def traces (A U m : PTm n) := samples (labels A U m) m m
def regular (A m : PTm n) := nonsingular (powers A m) m

def relation (A m : PTm n) := modulus (powers A m) m
def element (A m U : PTm n) := polynomial (powers A m) (traces A U m) (fstT U) m

ipra_subst pure
ipra_subst labels
ipra_subst powers
ipra_subst traces
ipra_subst regular
ipra_subst relation
ipra_subst element

theorem pure_at (A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (pure A m) i ≐ pairT (entry A i) qone := by
  refine (sequence_decode pureBody (x := A) hi).eqTrans ?_
  ipra_eval [pureBody]

theorem label_at (A U m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (labels A U m) i ≐ pairT (entry A i) (entry (sndT U) i) := by
  refine (sequence_decode labelBody (x := pairT A (sndT U)) hi).eqTrans ?_
  ipra_eval [labelBody]

theorem element_length (A m U : PTm n) : Γ ⊢[PRAAx] length (element A m U) ≐ m :=
  sequence_length _ _ _

theorem relation_length (A m : PTm n) : Γ ⊢[PRAAx] length (relation A m) ≐ m :=
  sequence_length _ _ _

theorem relation_moment (A V T m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] comparison (pure A m) V T m (m+m) R S)
    (rank : Γ ⊢[PRAAx] regular A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments (powers A m) (relation A m) m) i zero ≐
      embed (negative (trace T (i+m))) :=
  TerminalTraceClock.at_modulus _ _ _ _ _ _ _ hr h rank hi

theorem element_moment (A U V T m R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hD : Γ ⊢[PRAAx] le one (fstT U))
    (h : Γ ⊢[PRAAx] comparison (labels A U m) V T m m R S)
    (rank : Γ ⊢[PRAAx] regular A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (moments (powers A m) (element A m U) m) i zero ≐
      embed (normalize (signed T i) (fstT U)) :=
  TerminalTraceClock.at_polynomial _ _ _ _ _ _ _ _ _ hr hD h rank hi

#print axioms relation_moment
#print axioms element_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceGenerator
