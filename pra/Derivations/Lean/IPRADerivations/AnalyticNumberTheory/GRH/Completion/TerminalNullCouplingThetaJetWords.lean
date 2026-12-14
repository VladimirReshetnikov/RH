import IPRADerivations.Algebra.FiniteSeries.WordOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetProduct

/-! Transfer at the exact total-degree cutoff for exponent words in L variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalJetExponential (scales)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The corrected prefactor is supported on genuine monomials, including at degree zero. -/
theorem word_prefactor_support (p k F R S X U C d L W E : PTm n)
    (sW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) W)
    (sE : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) E) :
    let q := pw p k
    let N := wordLength d L
    let T := jetCorrection p k F R S X U C N E (quo d two)
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N (jetMul q F R S N W T) :=
  jet_prefactor_support wordMask (pairT d L) p k F R S X U C (wordLength d L) W E (quo d two)
    (word_mask_zero _ _) (word_support_closed _ _) sW sE

/-- The exponent and its error have no terms in total degrees zero or one.
Both the precision and the outer summation bound are computed from d and L. -/
theorem word_transfer_prefactor (p k F R S X U D I C d L W A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (sA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (sE : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) E)
    (hA : Γ ⊢[PRAAx] wordOrder d L (pw p k) F A two)
    (hE : Γ ⊢[PRAAx] wordOrder d L (pw p k) F E two) :
    let q := pw p k
    let N := wordLength d L
    let m := quo d two
    let B := jetPerturbation p k F R S X I N E
    let T := jetCorrection p k F R S X U C N E m
    Γ ⊢[PRAAx] jetMul q F R S N W (jetExponential p k F R S X d N (jetAdd q F N A B) m) ≐
      jetMul q F R S N (jetMul q F R S N W T) (jetExponential p k F R S X d N A m) := by
  have cut := word_half_cutoff (Γ := Γ) d L
  exact jet_transfer_prefactor W p k F R S X U D I C d (wordLength d L) A E
    (LeanProofs.IPRA.Algebra.FiniteSeries.wordBlock d L * two) (quo d two) hp hs hq hF hR root cut.andE₁
    (word_order_vanish _ _ _ _ _ _ sA hA) (word_order_vanish _ _ _ _ _ _ sE hE) cut.andE₂

#print axioms word_prefactor_support
#print axioms word_transfer_prefactor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
