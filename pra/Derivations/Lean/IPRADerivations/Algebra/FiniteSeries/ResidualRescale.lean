import IPRADerivations.Algebra.FiniteSeries.CommonPower
import IPRADerivations.Algebra.FiniteSeries.RescalePreimage
import IPRADerivations.Algebra.FiniteSeries.WeightedPrefactor

/-! # Rescale equally weighted substitutions with a prescribed residual factor -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_rescale_entry_congr (q F R S d L z : PTm n) {A B i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) (eq : Γ ⊢[PRAAx] entry A i ≐ entry B i) :
    Γ ⊢[PRAAx] entry (wordRescale q F R S d L z A) i ≐ entry (wordRescale q F R S d L z B) i :=
  (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) eq).eqTrans (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm)

theorem residual_product_constant (h : PTm 2) (q F R S p d L C m W x r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (weights : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift W) (var 0) ≐ Syn.shift r)) :
    let N := wordLength d L
    let D := wordDilation q F d L p (wordTable d L q F C)
    Γ ⊢[PRAAx] residualProduct h q F R S p d L C m W x ≐
      jetMul q F R S N D (jetPower q F R S N (jetProduct h q F R S N m x) r) :=
  jet_mul_congr _ _ _ _ _ (.eqRefl _) (weighted_product_constant _ _ _ _ _ _ _ _ _ _ hq hF hR weights)

theorem rescale_residual_forms (f : PTm 2) (q F R S p d L z w m W x A B C r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (weights : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift W) (var 0) ≐ Syn.shift r))
    (forms : Γ ⊢[PRAAx] linearForms f q F d L m x)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S (succ d) z A ≐ B) :
    let N := wordLength d L
    let T := wordTable d L q F C
    let U := wordPreimage q F R S d L w T
    let Y := residualProduct (evalFormBody f) q F R S p d L U m W (tripleData q F R S d L A x)
    Γ ⊢[PRAAx] wordRescale q F R S d L z Y ≐ jetMul q F R S N (wordDilation q F d L p T)
      (jetPower q F R S N (formProduct f q F R S d L m x B) r) := by
  intro N T U Y
  have h := residual_product_constant (evalFormBody f) q F R S p d L U m W
    (tripleData q F R S d L A x) r hq hF hR weights
  refine (word_rescale_congr _ _ _ _ _ _ (.eqRefl z) h).eqTrans ?_
  refine (rescale_dilated_forms f q F R S d L z m x A B r p U hq hF hR forms eq).eqTrans ?_
  exact word_preimage_dilated_power _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR inv (word_table_support _ _ _ _ _)

#print axioms word_rescale_entry_congr
#print axioms residual_product_constant
#print axioms rescale_residual_forms

end LeanProofs.IPRA.Algebra.FiniteSeries
