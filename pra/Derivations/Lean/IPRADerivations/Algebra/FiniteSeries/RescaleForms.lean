import IPRADerivations.Algebra.FiniteSeries.RescaleFamily
import IPRADerivations.Algebra.FiniteSeries.EvaluationRescale

/-! # One change of scale for a product of linear substitutions

Each factor evaluates the same univariate series at a different
supported homogeneous linear form. A single univariate identity
then suffices for every factor and every power of their product. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def linearForms (f : PTm 2) (q F d L m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    jetSupport wordMask (pairT (Syn.shift d) (Syn.shift L)) (Syn.shift q) (Syn.shift F)
      (wordLength (Syn.shift d) (Syn.shift L)) (inst2 f (var 0) (Syn.shift x)) ⋏
    wordHomogeneous (Syn.shift q) (Syn.shift F) (Syn.shift d) (Syn.shift L) one
      (inst2 f (var 0) (Syn.shift x)))
omit [Coefficients] in
ipra_subst linearForms [subst_jetSupport,subst_wordHomogeneous,subst_wordLength,subst_inst2,
  Syn.subst_shift,Syn.shift_subst]

def evalFormBody (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let u := sndT (sndT (var 1))
  evalJet (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (wordLength (fstT c) (sndT c))
    (inst2 f (var 0) (sndT u)) (fstT u)

theorem eval_form_body (f : PTm 2) (q F R S d L A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (evalFormBody f) i (tripleData q F R S d L A x) ≐
      evalJet q F R S d (wordLength d L) (inst2 f i x) A := by
  ipra_eval [evalFormBody,tripleData,subst_evalJet,subst_wordLength,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT d L) (pairT A x))
  exact eval_jet_congr _ _ _ _ _ _ (congrInst2 f (.eqRefl i) data.sndE.sndE) (.eqRefl _)

def formProduct (f : PTm 2) (q F R S d L m x A : PTm n) :=
  jetProduct (evalFormBody f) q F R S (wordLength d L) m (tripleData q F R S d L A x)
omit [Coefficients] in
ipra_subst formProduct [subst_jetProduct,subst_wordLength,subst_tripleData]

theorem rescale_form_product (f : PTm 2) (q F R S d L z m x A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (forms : Γ ⊢[PRAAx] linearForms f q F d L m x)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S (succ d) z A ≐ B) :
    let P := formProduct f q F R S d L m x
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) (P A) ⋏
      (wordRescale q F R S d L z (P A) ≐ P B) := by
  refine word_rescale_product (evalFormBody f) (evalFormBody f) _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  unfold rescaledFactors
  unfold linearForms at forms
  ipra_enter [hi] with [hq,hF,hR,eq] using [subst_tripleData,subst_jetRescale,pw]
  have row := forms.allOpen.wk.impE hi
  refine .andI ?_ ?_
  · ipra_rw [eval_form_body] using [subst_jetSupport]
    exact taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _)
      (word_support_closed _ _) row.andE₁
  ipra_rw [eval_form_body,eval_form_body] using [subst_wordRescale]
  exact (word_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR row.andE₁ row.andE₂).eqTrans
    (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) eq)

theorem rescale_form_product_power (f : PTm 2) (q F R S d L z m x A B r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (forms : Γ ⊢[PRAAx] linearForms f q F d L m x)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S (succ d) z A ≐ B) :
    let P := formProduct f q F R S d L m x
    let power := fun T => jetPower q F R S (wordLength d L) (P T) r
    Γ ⊢[PRAAx] wordRescale q F R S d L z (power A) ≐ power B := by
  have h := rescale_form_product _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR forms eq
  refine (word_rescale_power _ _ _ _ _ _ _ _ _ hq hF hR h.andE₁).eqTrans ?_
  exact jet_power_congr _ _ _ _ _ h.andE₂ (.eqRefl _)

#print axioms eval_form_body
#print axioms rescale_form_product
#print axioms rescale_form_product_power

end LeanProofs.IPRA.Algebra.FiniteSeries
