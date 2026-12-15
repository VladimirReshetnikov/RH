import IPRADerivations.Algebra.FiniteSeries.RescaleForms
import IPRADerivations.Algebra.FiniteSeries.PowerComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs

/-! # Pass one curve identity to a whole family of linear forms

The source is the program used by the factor computation. The target
evaluates one fixed univariate table at the original forms. The common
change of scale is applied just once to the resulting product. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open Primes (prime)
open Fermat (subst_prime)

variable {Γ : List (Fm PTm 1)}

theorem curve_program_product (l : PTm 2) (p k F R S X d L a h m x : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (forms : Γ ⊢[PRAAx] linearForms l (pw p k) F d L m x) :
    let q := pw p k
    let U := curveProgram l p k F R S X d L a h x
    Γ ⊢[PRAAx] jetProduct U q F R S (wordLength d L) m (var 0) ≐
      formProduct l q F R S d L m x (curveSeries p k F R S X d a h) := by
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  unfold linearForms at forms
  ipra_enter [hi] with [hp,hq,hF,hR] using [subst_tripleData,subst_curveSeries,pw,subst_prime]
  have row := forms.allOpen.wk.impE hi
  simp only [Syn.shift,pw,subst_ap2] at row
  rw [inst2_vars]
  refine .eqTrans ?_ (eval_form_body _ _ _ _ _ _ _ _ _ _).eqSymm
  exact (eval_curve_series _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR row.andE₁ row.andE₂).eqSymm

theorem curve_product_rescale (l : PTm 2) (p k F R S X d L a h m x z B r : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (forms : Γ ⊢[PRAAx] linearForms l (pw p k) F d L m x)
    (eq : Γ ⊢[PRAAx] jetRescale (pw p k) F R S (succ d) z (curveSeries p k F R S X d a h) ≐ B) :
    let q := pw p k
    let N := wordLength d L
    let U := curveProgram l p k F R S X d L a h x
    let P := jetProduct U q F R S N m (var 0)
    Γ ⊢[PRAAx] wordRescale q F R S d L z (jetPower q F R S N P r) ≐
      jetPower q F R S N (formProduct l q F R S d L m x B) r := by
  have prod := curve_program_product l p k F R S X d L a h m x hp hq hF hR forms
  exact (word_rescale_congr _ _ _ _ _ _ (.eqRefl _)
    (jet_power_congr _ _ _ _ _ prod (.eqRefl _))).eqTrans
      (rescale_form_product_power _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR forms eq)

#print axioms curve_program_product
#print axioms curve_product_rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
