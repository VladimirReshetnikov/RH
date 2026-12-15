import IPRADerivations.Algebra.FiniteSeries.RescaleForms
import IPRADerivations.Algebra.FiniteSeries.RescaleScalarDegree
import IPRADerivations.Algebra.FiniteSeries.WordTable

/-! # A dilated factor times a power of a product of forms

The residual word table can have arbitrary coefficients. Rescale it
before dilation, and pass the same change of variable to the single
univariate table used by the family. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem form_product_support (f : PTm 2) (q F R S d L m x A : PTm n)
    (forms : Γ ⊢[PRAAx] linearForms f q F d L m x) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L)
      (formProduct f q F R S d L m x A) := by
  refine jet_support_product _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) ?_
  unfold linearForms at forms
  ipra_enter [hi] using [subst_tripleData,subst_wordLength]
  ipra_rw [eval_form_body] using [subst_jetSupport]
  exact taylor_at_support _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _)
    (word_support_closed _ _) (forms.allOpen.wk.impE hi).andE₁

theorem jet_unit_mul_power (q F R S N A B r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let P := jetMul q F R S N A (jetPower q F R S N B r)
    Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N) P ≐ P := by
  have comm := jet_mul_comm q F R S N A (jetPower q F R S N B r) (le_trans Common.one_le_two hq) hF
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) comm).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (jet_power_unit _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans comm.eqSymm

theorem rescale_dilated_forms (f : PTm 2) (q F R S d L z m x A B r p C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (forms : Γ ⊢[PRAAx] linearForms f q F d L m x)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S (succ d) z A ≐ B) :
    let N := wordLength d L
    let P := fun T => jetPower q F R S N (formProduct f q F R S d L m x T) r
    let W := wordTable d L q F C
    let D := wordDilation q F d L p
    let Z := wordRescale q F R S d L z
    Γ ⊢[PRAAx] Z (jetMul q F R S N (D W) (P A)) ≐ jetMul q F R S N (D (Z W)) (P B) := by
  intro N P W D Z
  refine (word_rescale_mul _ _ _ _ _ _ _ _ _ hq hF hR ?_ ?_).eqTrans ?_
  · exact degree_weights_support _ _ _ _ _ _ _ (word_table_support _ _ _ _ _)
  · exact jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _)
      (form_product_support _ _ _ _ _ _ _ _ _ _ forms)
  exact jet_mul_congr _ _ _ _ _ (word_rescale_dilation _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (rescale_form_product_power _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR forms eq)

theorem rescale_dilated_forms_degree (f : PTm 2) (q F R S d L z m x A B r p C a b e k j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (forms : Γ ⊢[PRAAx] linearForms f q F d L m x)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S (succ d) z A ≐ B)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z a ≐ coeffScale q F b (coeffUnit q F R S))
    (w : Γ ⊢[PRAAx] word d L e k) (hk : Γ ⊢[PRAAx] le k d)
    (multiple : Γ ⊢[PRAAx] k ≐ a*j) :
    let N := wordLength d L
    let P := fun T => jetPower q F R S N (formProduct f q F R S d L m x T) r
    let W := wordTable d L q F C
    let D := wordDilation q F d L p
    let Z := wordRescale q F R S d L z
    let i := wordIndex d L e k
    Γ ⊢[PRAAx] coeffScale q F (pw b j) (entry (jetMul q F R S N (D W) (P A)) i) ≐
      entry (jetMul q F R S N (D (Z W)) (P B)) i := by
  intro N P W D Z i
  have unit := jet_unit_mul_power q F R S N (D W) (formProduct f q F R S d L m x A) r hq hF hR
  refine (rescale_unit_fixed_degree _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR unit hz w hk multiple).eqSymm.eqTrans ?_
  exact entry_congr (rescale_dilated_forms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR forms eq) (.eqRefl _)

#print axioms form_product_support
#print axioms jet_unit_mul_power
#print axioms rescale_dilated_forms
#print axioms rescale_dilated_forms_degree

end LeanProofs.IPRA.Algebra.FiniteSeries
