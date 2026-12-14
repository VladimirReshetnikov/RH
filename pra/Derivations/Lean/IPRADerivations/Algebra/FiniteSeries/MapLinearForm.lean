import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.LinearForm

/-! # Transport a linear form by its entries

Only the live column indices of the two coefficient rows and
the two families of variables have to agree under the map. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_linear_form (f : PTm 2) (q F R S p J r s x N t A B V W : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 f (entry (Syn.shift A) (var 0)) (Syn.shift x) ≐ entry (Syn.shift B) (var 0)))
    (vars : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (entry (Syn.shift V) (var 0)) ≐
        entry (Syn.shift W) (var 0))) :
    Γ ⊢[PRAAx] jetMap f N x (linearForm q F R S N t A V) ≐ linearForm p J r s N t B W := by
  refine jet_map_sum f formBody formBody _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [hi] with [hom] using [subst_coeffHom,subst_formData]
  refine (jet_map_congr f _ _ (form_at _ _ _ _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (form_at _ _ _ _ _ _ _ _).eqSymm)
  exact (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_act_congr _ _ _ _ _ (row.allOpen.wk.impE hi) (vars.allOpen.wk.impE hi))

#print axioms map_linear_form

end LeanProofs.IPRA.Algebra.FiniteSeries
