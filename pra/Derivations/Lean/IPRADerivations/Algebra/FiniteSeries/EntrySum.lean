import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Equality of finite sums at one position -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem entry_sum_congr (f g : PTm 2) (q F N t x y i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift i) ≐
      entry (inst2 g (var 0) (Syn.shift y)) (Syn.shift i))) :
    Γ ⊢[PRAAx] entry (jetSum f q F N t x) i ≐ entry (jetSum g q F N t y) i := by
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_sum_at _ _ _ _ _ _ _ hi).eqSymm)
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hu]
  exact (jet_slice_at _ _ _ _).eqTrans ((h.allOpen.wk.impE hu).eqTrans (jet_slice_at _ _ _ _).eqSymm)

#print axioms entry_sum_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
