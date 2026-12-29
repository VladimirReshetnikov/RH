import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms

/-! # Changing the programs for a grouped sum -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra
open GaussianRationalFubini (row_body_at row_entry)
open RationalArithmetic (select_one subst_select)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalKernel (sum_eq)
open RationalSumZero (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {t t' W W' : PTm 2} {K x y : PTm n}

theorem grouped_congr (j : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      inst2 t (var 0) (Syn.shift x) ≐ inst2 t' (var 0) (Syn.shift y) ⋏
      inst2 W (var 0) (Syn.shift x) ≐ inst2 W' (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] inst2 (grouped t W) j (pairT K x) ≐ inst2 (grouped t' W') j (pairT K y) := by
  refine (grouped_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (grouped_at _ _ _ _ _).eqSymm)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_inst2,subst_pairT]
  rw [← row_body_at,← row_body_at]
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm)
  rw [send_at,send_at]
  have e := rows.allOpen.wk.impE hi
  ipra_rw [e.andE₁,e.andE₂] using [subst_eqb,subst_select]

theorem grouped_zero (t : PTm 2) (j : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      inst2 W (var 0) (Syn.shift x) ≐ scalarZero)) :
    Γ ⊢[PRAAx] inst2 (grouped t W) j (pairT K x) ≐ scalarZero := by
  refine (grouped_at _ _ _ _ _).eqTrans (sum_of_zero _ _ _ ?_)
  ipra_enter [hi] using [subst_inst2,subst_pairT,subst_scalarZero]
  ipra_scope i _ _ shifting [j,x]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ?_
  have off := rows.allOpen.wk.impE hi
  ipra_cases (eq_or_ne j' (inst2 t i x')) as [hit,miss] with [off]
  · rw [send_at]
    exact (select_one _ _ _ (eqb_of_eq hit.eqSymm)).eqTrans off
  · exact send_miss _ miss

#print axioms grouped_congr
#print axioms grouped_zero

end LeanProofs.IPRA.Analysis.RationalFiberSum
