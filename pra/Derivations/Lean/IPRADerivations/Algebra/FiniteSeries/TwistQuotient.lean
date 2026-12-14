import IPRADerivations.Algebra.FiniteSeries.JetRescaleInitial
import IPRADerivations.Algebra.FiniteSeries.UnitQuotient
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization

/-! # The quotient by the twisted series

All coefficients are computed by powers and products in the finite
algebra. The two cancellation identities track the normalization of
the factor that remains. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def twistQuotient (p k F R S d z g Y : PTm n) :=
  let q := pw p k
  let N := succ d
  jetQuotient q F R S N Y (jetTwist q F R S N z (twistExponent p k d g) Y)
omit [Coefficients] in
ipra_subst twistQuotient [pw,subst_jetQuotient,subst_jetTwist,subst_twistExponent]

theorem jet_dilation_normalized (q F N p W : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let A := jetDilation q F N p W
    Γ ⊢[PRAAx] jetScale q F N one A ≐ A := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScale,subst_jetDilation]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_dilation_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_dilation_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [one_mul] using [subst_coeffScale]

theorem twist_quotient_normalized (p k F R S d z g Y : PTm n)
    (pos : Γ ⊢[PRAAx] le one (pw p k)) :
    let Q := twistQuotient p k F R S d z g Y
    Γ ⊢[PRAAx] jetScale (pw p k) F (succ d) one Q ≐ Q :=
  jet_scale_one_product _ _ _ _ _ _ _ pos

variable [ModularCoefficients]

theorem twist_quotient_mul (p k F R S d z g Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (succ d) Y (jetUnit (pw p k) F R S (succ d)) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S) :
    let q := pw p k
    let T := jetTwist q F R S (succ d) z (twistExponent p k d g) Y
    Γ ⊢[PRAAx] jetMul q F R S (succ d) T (twistQuotient p k F R S d z g Y) ≐ Y :=
  jet_quotient_mul _ _ _ _ _ _ _ hq hF hR fixed (jet_twist_fixed _ _ _ _ _ _ _ _ hq hF hR)
    (jet_twist_initial _ _ _ _ _ _ _ _ hq hF hR init)

theorem twist_quotient_of_relation (p k F R S d e z g W Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (fixed : let q := pw p k
      let A := jetDilation q F (succ d) p W
      Γ ⊢[PRAAx] jetMul q F R S (succ d) A (jetUnit q F R S (succ d)) ≐ A)
    (rel : Γ ⊢[PRAAx] univariateTwist p k F R S d e z g W Y) :
    Γ ⊢[PRAAx] twistQuotient p k F R S d z g Y ≐ jetDilation (pw p k) F (succ d) p W :=
  jet_quotient_of_mul _ _ _ _ _ _ _ _ hq hF hR fixed (jet_twist_fixed _ _ _ _ _ _ _ _ hq hF hR)
    (jet_twist_initial _ _ _ _ _ _ _ _ hq hF hR init) rel.andE₂

#print axioms jet_dilation_normalized
#print axioms twist_quotient_normalized
#print axioms twist_quotient_mul
#print axioms twist_quotient_of_relation

end LeanProofs.IPRA.Algebra.FiniteSeries
