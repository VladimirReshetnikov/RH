import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientLift

/-! Read the left minor product at its actual source powers. Each such product is integral at the chosen prime. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open MinorLift (gate subst_gate subst_spaced kernel subst_kernel)
open Primes (prime)
open Fermat (subst_prime)
open SpreadCodedPAdicIntegrality (qIntegral qIntegral_congr)
open MinorSite (localLeft subst_localLeft subst_valid subst_weight)
open MinorSource (active subst_active)
open MinorAxis (setup subst_setup)
open MinorSubst (powerSites leftValue fitsSource wordCount)
open TerminalFillingProductAction (subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem left_value_integral (p b z Q N m S V r i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (fits : Γ ⊢[PRAAx] fitsSource m V r) (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] qIntegral p (leftValue (powerSites b (visibleNat z) Q N m) m S V r i) := by
  have labels := MinorSubst.left_word_labels _ _ _ _ _ _ _ layout fits hi
  have e := (MinorSubst.left_word_value (MinorSubst.powerVector b (visibleNat z) (MinorSubst.volume Q N m))
    _ _ _ _ _ _ _ layout fits hi).eqTrans
    ((MinorSubst.power_specialization _ b _ (visibleNat z) _ labels).eqTrans
      (TerminalFillingPolynomialProduct.filling_polynomial_value _ _ _ _))
  exact qIntegral_congr _ e.eqSymm (filling_value_integral _ _ _ _ _ hp)

theorem left_minor_integral (p T D Q b z s i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    Γ ⊢[PRAAx] qIntegral p (localLeft (active T D Q b (visibleNat z)) D s i) := by
  have lay := MinorAxis.setup_at T D Q s h hs
  have fit := MinorAxis.fits_of_prefix _ _ _ _ _ _ lay.andE₂ (MinorSite.valid_at D Q s ok hs)
  have size : Γ ⊢[PRAAx] TerminalFillingProductAction.retainedFillingCount (MinorSite.diagram D s) (MinorSite.count D s) ≐
      TerminalFillingProductAction.retainedFillingCount
        (MinorSite.prefixDiagram (MinorAxis.eField (entry T s)) (MinorAxis.mField (entry T s))
          (MinorAxis.sField (entry T s)) (MinorAxis.vField (entry T s)) (MinorSite.count D s))
        (MinorSite.count D s) := by
    ipra_congr (TerminalFillingProductAction.retainedFillingCount (var 0) (var 1) : PTm 2)
      with [lay.andE₂,.eqRefl (MinorSite.count D s)] using [subst_retainedFillingCount]
  have hi' := lt_congr (.eqRefl i) (size.eqTrans (MinorSite.prefix_count _ _ _ _ _)) hi
  have a := (MinorAxis.actions_at (MinorSource.sample T Q b (visibleNat z)) D Q s hs).eqTrans
    (MinorSource.action_sample T Q b (visibleNat z) s (MinorSite.count D s) hs)
  unfold localLeft active
  ipra_rw [a,lay.andE₂,MinorSite.prefix_left _ _ _ _ _ _ _ hi'] using
    [subst_weight,SpreadCodedPAdicIntegrality.subst_qIntegral]
  exact left_value_integral _ _ _ _ _ _ _ _ _ _ hp lay.andE₁ fit hi'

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
