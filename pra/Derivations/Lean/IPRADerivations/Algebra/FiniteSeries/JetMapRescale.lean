import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Algebra.FiniteSeries.JetRescale

/-! # Coefficient maps commute with rescaling the variable -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_rescale (f : PTm 2) (Q D R S q J r s x N z A : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f N x (jetRescale Q D R S N z A) ≐
      jetRescale q J r s N (inst2 f z x) (jetMap f N x A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hom] using [subst_coeffHom,subst_jetMap,subst_jetRescale,subst_inst2]
  refine (jet_map_at f _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 f (jet_rescale_at _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (coeff_map_power f _ _ _ _ _ _ _ _ _ _ _ hom)
    (jet_map_at f _ _ _ _ hi).eqSymm

#print axioms jet_map_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
