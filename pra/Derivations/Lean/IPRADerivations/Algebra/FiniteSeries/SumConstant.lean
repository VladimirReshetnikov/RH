import IPRADerivations.Algebra.FiniteSeries.SingleSlot
import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Constant coefficient of a finite sum with a single contributing term -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_sum_constant (f : PTm 2) (q F R S N m x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hN : Γ ⊢[PRAAx] lt zero N)
    (init : Γ ⊢[PRAAx] entry (inst2 f zero x) zero ≐ coeffUnit q F R S)
    (off : Γ ⊢[PRAAx] Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (succ m)) ⟶
      entry (inst2 f (var 0) (Syn.shift x)) zero ≐ coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] entry (jetSum f q F N (succ m) x) zero ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  have sq := unit_square q F R S hq hF hR
  refine (jet_sum_at _ _ _ _ _ _ _ hN).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ zero pos (Common.one_le_succ m) ?_).eqTrans ?_
  · ipra_enter [hi,ne] using [subst_pairT]
    refine (jet_slice_at _ _ _ _).eqTrans ((off.allOpen.wk2.impE ?_).impE hi)
    ipra_cases (zero_or_succ (var 0)) as [z,s] with [ne]
    · exact .botE _ (ne.impE z.eqSymm)
    · exact Common.one_le_of_pos s
  · exact (sum_congr _ _ (.eqRefl _) ((jet_slice_at _ _ _ _).eqTrans
      (init.eqTrans sq.eqSymm))).eqTrans ((zero_add_product _ _ _ _ _ _ pos).eqTrans sq)

#print axioms jet_sum_constant

end LeanProofs.IPRA.Algebra.FiniteSeries
