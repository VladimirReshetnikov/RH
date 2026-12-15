import IPRADerivations.Algebra.FiniteSeries.RationalLinearEvaluation
import IPRADerivations.Algebra.FiniteSeries.RationalRootWordFold

/-! # A rational series evaluated at a family of linear forms

The same table of series coefficients is used for every row.
Only the linear forms themselves require separate comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalTupleProduct (fold subst_fold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalFormBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  rationalLinearEval (fstT a) (sndT a) (entry (fstT b) (var 0)) (sndT b)

theorem rational_form_body (d U Z A i : PTm n) :
    Γ ⊢[PRAAx] inst2 rationalFormBody i (pairT (pairT d U) (pairT Z A)) ≐
      rationalLinearEval d U (entry Z i) A := by
  ipra_eval [rationalFormBody,subst_rationalLinearEval,subst_entry]

def rationalFormProduct (d U L Z A : PTm n) :=
  fold rationalFormBody (wordLength d U) L (pairT (pairT d U) (pairT Z A))
ipra_subst rationalFormProduct [subst_fold,subst_wordLength]

variable [Coefficients]

def integralForms (g : PTm 2) (p k F R S X d U L Z y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    uniformPrefix (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift X) zero (wordLength (Syn.shift d) (Syn.shift U))
      (entry (Syn.shift Z) (var 0)) (inst2 g (var 0) (Syn.shift y)))
omit [Coefficients] in
ipra_subst integralForms [Syn.subst_shift,Syn.shift_subst,subst_uniformPrefix,
  subst_wordLength,subst_entry,subst_inst2]

theorem scaled_linear_product [ModularCoefficients] (g : PTm 2)
    (p k F R S X d U L Z y A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hz : Γ ⊢[PRAAx] integralForms g p k F R S X d U L Z y)
    (ha : Γ ⊢[PRAAx] scaledPrefix p k F R S X (succ d) A B)
    (forms : Γ ⊢[PRAAx] linearForms g (pw p k) F d U L y) :
    Γ ⊢[PRAAx] scaledWords p k F R S X d U (rationalFormProduct d U L Z A)
      (formProduct g (pw p k) F R S d U L y B) := by
  refine scaled_form_product rationalFormBody g _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR ?_
  unfold integralForms at hz
  unfold linearForms at forms
  ipra_enter [hi] with [hp,hq,hF,hR,ha] using [subst_prime,subst_scaledPrefix,pw]
  ipra_rw [rational_form_body] using [subst_scaledWords]
  have shape := forms.allOpen.wk.impE hi
  simp only [Syn.shift,pw,subst_ap2] at shape
  exact scaled_linear_eval _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR (hz.allOpen.wk.impE hi)
    ha shape.andE₁ shape.andE₂

#print axioms rational_form_body
#print axioms scaled_linear_product

end LeanProofs.IPRA.Algebra.FiniteSeries
