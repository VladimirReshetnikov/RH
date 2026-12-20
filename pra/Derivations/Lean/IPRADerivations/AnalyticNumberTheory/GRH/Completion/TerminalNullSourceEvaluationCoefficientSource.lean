import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientLift

/-! Read the left minor product at its actual source powers. Each such product is integral at the chosen prime. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open SpreadCodedPAdicIntegrality (qIntegral qIntegral_congr)
open MinorSite (localLeft subst_localLeft subst_valid)
open MinorSource (active subst_active)
open MinorAxis (setup subst_setup)
open MinorSubst (powerSites leftValue fitsSource wordCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem left_value_integral (p b z Q N m S V r i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (fits : Γ ⊢[PRAAx] fitsSource m V r) (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] qIntegral p (leftValue (powerSites b (visibleNat z) Q N m) m S V r i) :=
  qIntegral_congr _ ((MinorSubst.left_word_polynomial b (visibleNat z) Q N m S V r i
    layout fits hi).eqTrans (TerminalFillingPolynomialProduct.filling_polynomial_value _ _ _ _)).eqSymm
    (filling_value_integral _ _ _ _ _ hp)

theorem left_minor_integral (p T D Q b z s i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    Γ ⊢[PRAAx] qIntegral p (localLeft (active T D Q b (visibleNat z)) D s i) :=
  qIntegral_congr _ ((MinorSource.local_left_at T D Q b (visibleNat z) s i h ok hs hi).eqTrans
    (TerminalFillingPolynomialProduct.filling_polynomial_value _ _ _ _)).eqSymm
    (filling_value_integral _ _ _ _ _ hp)

theorem left_integral (p T D Q b z s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] leftIntegral p (active T D Q b (visibleNat z)) D s := by
  unfold leftIntegral
  ipra_enter [hi] with [hp,h,ok,hs] using [subst_setup,subst_prime,subst_valid,
    subst_active,subst_visibleNat,subst_localLeft,subst_retainedSize]
  exact left_minor_integral _ _ _ _ _ _ _ _ hp h ok hs hi

theorem source_interpolation (p k F W j T D Q b z s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hj : Γ ⊢[PRAAx] lt j F) (hs : Γ ⊢[PRAAx] lt s Q)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    let X := active T D Q b (visibleNat z)
    Γ ⊢[PRAAx] qAgrees p k (liftedCoefficient (pw p k) F W j X D s)
      (interpolation W j (MinorLift.bound D (retainedBase D Q) F Q) X D s) :=
  lifted_interpolation _ _ _ _ _ _ _ _ _ hp hW hj hs ok (left_integral _ _ _ _ _ _ _ hp h ok hs)

#print axioms left_value_integral
#print axioms left_minor_integral
#print axioms left_integral
#print axioms source_interpolation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
