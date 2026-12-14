import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Sum a coefficient identity at one fixed output position -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_entry_sum (f g : PTm 2) (q F N a t x y i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift i) ≐
        coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift a)
          (entry (inst2 g (var 0) (Syn.shift y)) (Syn.shift i)))) :
    Γ ⊢[PRAAx] entry (jetSum f q F N t x) i ≐
      coeffScale q F a (entry (jetSum g q F N t y) i) := by
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (jet_sum_at _ _ _ _ _ _ _ hi)).eqSymm
  refine .eqSymm (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hu]
  refine (scalar_right_congr _ _ _ (jet_slice_at _ _ _ _)).eqTrans ?_
  exact (h.allOpen.wk.impE hu).eqSymm.eqTrans (jet_slice_at _ _ _ _).eqSymm

#print axioms scaled_entry_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
