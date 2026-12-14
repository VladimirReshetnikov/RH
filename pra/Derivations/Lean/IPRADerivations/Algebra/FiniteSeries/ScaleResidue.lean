import IPRADerivations.Algebra.FiniteSeries.FactorActions
import IPRADerivations.Algebra.FiniteSeries.TaylorDilation
import IPRADerivations.Foundations.SequenceEntries

/-! # Reduce scalar multipliers modulo the coefficient modulus -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open ModularCoefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_scale_swap (q F N a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N a (jetScale q F N b A) ≐ jetScale q F N b (jetScale q F N a A) :=
  (jet_scale_comp _ _ _ _ _ _ hq).eqTrans ((jet_scale_congr _ _ _ (mul_comm _ _) (.eqRefl _)).eqTrans
    (jet_scale_comp _ _ _ _ _ _ hq).eqSymm)

variable [ModularCoefficients]

theorem jet_scale_residue (q F N a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] jetScale q F N a A ≐ jetScale q F N b A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,eq] using [subst_jetScale,rem]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  refine (coeff_scale_rem _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ hq).eqSymm)
  ipra_rw [eq] using [subst_coeffScale]

#print axioms jet_scale_swap
#print axioms jet_scale_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
