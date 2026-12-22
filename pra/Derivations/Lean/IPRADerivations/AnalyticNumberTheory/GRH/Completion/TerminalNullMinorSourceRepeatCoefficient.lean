import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalGridExponentZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceRepetition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetFillingCoefficients

/-! # A repeated row label kills every coefficient of a source filling

Use the numerical grid of the actual coefficient buffer. The repeated
column belongs to the fixed target table V and need not be found again
when the word or the grid point changes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qzero subst_qzero subst_evaluate)
open GaussianRationalFiniteRoots (roots)
open GaussianRationalFiniteGridIdentity (exponent_zero)
open TerminalJetDivisibility (coefficient)
open TerminalFillingPolynomialProduct (filling_polynomial_length)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial)
open MinorSite (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem roots_of_repeat (D E V G C m Q N w b R s c i j : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (words D Q)) (hs : Γ ⊢[PRAAx] lt s Q)
    (hc : Γ ⊢[PRAAx] lt c (count D s)) (ij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j (sndT (entry (entry V s) c)))
    (dup : Γ ⊢[PRAAx] entry (fstT (entry (entry V s) c)) i ≐ entry (fstT (entry (entry V s) c)) j) :
    Γ ⊢[PRAAx] roots (rowPolynomial (family (records D E V G C m Q N) D Q) b (width D Q) w) R := by
  unfold roots
  ipra_enter [_ht] with [hw,hs,hc,ij,hj,dup] using [subst_entry,subst_count,subst_words,subst_records,
    subst_family,subst_width,subst_rowPolynomial,subst_evaluate,subst_qzero]
  exact row_zero_of_repeat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hs hc ij hj dup

theorem coefficient_zero_of_repeat (D E V G C m Q N w d e s c i j : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (words D Q)) (hs : Γ ⊢[PRAAx] lt s Q)
    (hc : Γ ⊢[PRAAx] lt c (count D s)) (ij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j (sndT (entry (entry V s) c)))
    (dup : Γ ⊢[PRAAx] entry (fstT (entry (entry V s) c)) i ≐ entry (fstT (entry (entry V s) c)) j) :
    Γ ⊢[PRAAx] coefficient (entry (family (records D E V G C m Q N) D Q) w) (width D Q) d e ≐ qzero := by
  let F := entry (family (records D E V G C m Q N) D Q) w
  exact exponent_zero (filling_polynomial_length F (succ d) (width D Q))
    (roots_of_repeat D E V G C m Q N w (succ d) _ s c i j hw hs hc ij hj dup)
    (filling_coefficient_canonical F (succ d) (width D Q) e)

#print axioms roots_of_repeat
#print axioms coefficient_zero_of_repeat

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
