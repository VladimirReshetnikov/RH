import IPRADerivations.Algebra.FiniteSeries.ZeroSeries
import IPRADerivations.Algebra.FiniteSeries.SumDelta

/-! # Recognize a finite sum with a single initial unit term -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_sum_unit (f : PTm 2) (q F R S N m x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (init : Γ ⊢[PRAAx] inst2 f zero x ≐ jetUnit q F R S N)
    (off : Γ ⊢[PRAAx] Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetSum f q F N (succ m) x ≐ jetUnit q F R S N := by
  refine (jet_sum_delta _ _ _ _ _ _ zero (le_trans Common.one_le_two hq)
    (Common.one_le_succ m) ?_).eqTrans
      ((jet_add_congr _ _ _ (.eqRefl _) init).eqTrans (jet_zero_add_unit _ _ _ _ _ hq hF hR))
  · ipra_enter [hi,ne] using [subst_jetZero]
    refine (off.allOpen.wk2.impE ?_).impE hi
    ipra_cases (zero_or_succ (var 0)) as [z,s] with [ne]
    · exact .botE _ (ne.impE z.eqSymm)
    · exact Common.one_le_of_pos s

#print axioms jet_sum_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
