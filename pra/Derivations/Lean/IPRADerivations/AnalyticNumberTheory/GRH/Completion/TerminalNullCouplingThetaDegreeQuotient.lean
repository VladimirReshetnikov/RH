import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaExactQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedProduct
import IPRADerivations.Algebra.FiniteSeries.WordProjection

/-! # Divide each coordinate by the clearing power of its degree

A successful test only recovers a representative of the coefficient.
Multiplying it back gives exactly the original normalized residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vectorMultiple (F m A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift F) ⟶ dvd (Syn.shift m) (entry (Syn.shift A) (var 0)))
ipra_subst vectorMultiple [FactorVector.subst_dvd,subst_entry,Syn.subst_shift,Syn.shift_subst]

def degreeDivisible (p F d L A : PTm n) :=
  let i := var 0
  Fm.all (lt i (wordLength (Syn.shift d) (Syn.shift L)) ⟶
    vectorMultiple (Syn.shift F) (pw (Syn.shift p) (quo i (FiniteSeries.wordBlock (Syn.shift d) (Syn.shift L))))
      (entry (Syn.shift A) i))
ipra_subst degreeDivisible [subst_vectorMultiple,subst_wordLength,FiniteSeries.subst_wordBlock,
  subst_entry,Syn.subst_shift,Syn.shift_subst,pw,quo]

theorem degree_divisible_at {p F d L A i : PTm n}
    (div : Γ ⊢[PRAAx] degreeDivisible p F d L A) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] vectorMultiple F (pw p (quo i (FiniteSeries.wordBlock d L))) (entry A i) := by
  ipra_elim div at i with [hi] using [degreeDivisible,subst_vectorMultiple,subst_wordLength,
    FiniteSeries.subst_wordBlock,subst_entry,pw,quo]

def quotientLayer : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let j := quo (var 0) (FiniteSeries.wordBlock (fstT b) (sndT b))
  quotientVector (pw (fstT a) j) (sndT a) (entry (sndT (var 1)) (var 0))

def quotientLayers (p F d L A : PTm n) :=
  sequence quotientLayer (wordLength d L) (pairT (pairT (pairT p F) (pairT d L)) A)
ipra_subst quotientLayers [subst_sequence,subst_wordLength]

def quotientWords (p F d L A : PTm n) := wordProjection d L (quotientLayers p F d L A)
ipra_subst quotientWords [subst_wordProjection,subst_quotientLayers]

theorem quotient_layers_at (p F d L A i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (quotientLayers p F d L A) i ≐
      quotientVector (pw p (quo i (FiniteSeries.wordBlock d L))) F (entry A i) := by
  refine (sequence_decode quotientLayer hi).eqTrans ?_
  ipra_eval [quotientLayer,subst_quotientVector,pw,quo,FiniteSeries.subst_wordBlock,subst_entry]

theorem quotient_words_at (p F d L A i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (w : Γ ⊢[PRAAx] inst2 wordMask i (pairT d L) ≐ zero) :
    Γ ⊢[PRAAx] entry (quotientWords p F d L A) (rem i (FiniteSeries.wordBlock d L)) ≐
      quotientVector (pw p (quo i (FiniteSeries.wordBlock d L))) F (entry A i) :=
  (word_projection_hit _ _ _ _ hi w).eqTrans (quotient_layers_at _ _ _ _ _ _ hi)

#print axioms degree_divisible_at
#print axioms quotient_layers_at
#print axioms quotient_words_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
