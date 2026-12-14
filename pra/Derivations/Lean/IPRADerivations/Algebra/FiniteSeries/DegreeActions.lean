import IPRADerivations.Algebra.FiniteSeries.DegreeWeights
import IPRADerivations.Foundations.SequenceEntries

/-! # Degree weights commute with constant actions

The coefficient and the scalar multiplying every term are fixed.
No assumption about the entries of the series is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_weights_scale (f : PTm 2) (q F d U c A x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d U
    Γ ⊢[PRAAx] degreeWeights f q F d U (jetScale q F N c A) x ≐
      jetScale q F N c (degreeWeights f q F d U A x) := by
  intro N
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold N
  ipra_enter [hi] with [hq] using [subst_degreeWeights,subst_wordLength,subst_jetScale]
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_scale_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (degree_weight_at _ _ _ _ _ _ _ _ hi)).eqSymm
  refine (scale_mul _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq).eqSymm)
  ipra_rw [mul_comm] using [subst_coeffScale]

theorem degree_weights_act (f : PTm 2) (q F R S d U C A x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let N := wordLength d U
    Γ ⊢[PRAAx] degreeWeights f q F d U (jetAct q F R S N C A) x ≐
      jetAct q F R S N C (degreeWeights f q F d U A x) := by
  intro N
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold N
  ipra_enter [hi] with [hq,hF] using [subst_degreeWeights,subst_wordLength,subst_jetAct]
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _) (degree_weight_at _ _ _ _ _ _ _ _ hi)).eqSymm
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm

#print axioms degree_weights_scale
#print axioms degree_weights_act

end LeanProofs.IPRA.Algebra.FiniteSeries
