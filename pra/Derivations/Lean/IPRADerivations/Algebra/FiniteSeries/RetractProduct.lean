import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # Retract one product after evaluating in a coefficient extension

The retraction is only applied to a completed product. It need
not preserve multiplication or even addition on the extension.
The last factor can be read from an entire mapped table. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem retract_product (f g : PTm 2) (q F R S J r s x y A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q F x y) :
    Γ ⊢[PRAAx] inst2 g (coeffMul q J r s (inst2 f A x) (inst2 f B x)) y ≐
      coeffMul q F R S A B :=
  (congrInst2 g (coeff_map_mul f _ _ _ _ _ _ _ _ _ A B hom).eqSymm (.eqRefl _)).eqTrans
    (coeff_retraction_at f g _ _ _ _ _ ret (one_product _ _ _ _ _ _ hq))

theorem retract_product_at (f g : PTm 2) (q F R S J r s x y N A B C T i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q F x y)
    (ha : Γ ⊢[PRAAx] inst2 f A x ≐ C) (hb : Γ ⊢[PRAAx] jetMap f N x B ≐ T)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 g (coeffMul q J r s C (entry T i)) y ≐
      coeffMul q F R S A (entry B i) := by
  have e := (entry_congr hb.eqSymm (.eqRefl i)).eqTrans (jet_map_at f _ _ _ _ hi)
  exact (congrInst2 g (mul_pair_congr _ _ _ _ ha.eqSymm e) (.eqRefl _)).eqTrans
    (retract_product f g _ _ _ _ _ _ _ _ _ _ _ hq hom ret)

#print axioms retract_product
#print axioms retract_product_at

end LeanProofs.IPRA.Algebra.FiniteSeries
