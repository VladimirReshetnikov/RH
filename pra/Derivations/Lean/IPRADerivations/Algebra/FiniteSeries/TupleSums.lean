import IPRADerivations.Algebra.FiniteSeries.Blocks
import IPRADerivations.Algebra.FiniteSeries.TupleChoices
import IPRADerivations.Algebra.FiniteSeries.Rectangle

/-! # Summing products over all radix words, one digit at a time -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- At length zero, the unique empty word contributes the unit table. -/
theorem tuple_sum_zero (g : PTm 2) (q F R S N M y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetSum (tupleBody g) q F N (pw M zero) (tupleData q F R S N zero M y) ≐
      jetUnit q F R S N := by
  ipra_rw [pw_zero] using [subst_jetSum]
  have hu := jet_unit_one q F R S N hq hF hR
  refine .eqTrans ?_ hu
  refine jet_sum_one _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  exact (tuple_at _ _ _ _ _ _ _ _ _ _).eqTrans ((jet_product_zero _ _ _ _ _ _ _).eqTrans hu.eqSymm)

private theorem tuple_block (g : PTm 2) (q F R S N L M y v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hv : Γ ⊢[PRAAx] lt v M) :
    Γ ⊢[PRAAx] jetSum (offB (tupleBody g)) q F N (pw M L)
        (pairT (pw M L * v) (tupleData q F R S N (succ L) M y)) ≐
      jetMul q F R S N
        (jetSum (tupleBody g) q F N (pw M L) (tupleData q F R S N L M y))
        (inst2 g v (pairT L y)) := by
  refine .eqSymm ((jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans ?_)
  refine jet_sum_product _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hw] with [hq,hF,hv] using [subst_tupleData,subst_inst2,pw]
  refine (jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans ?_
  refine .eqSymm ((inst2_offB_pair _ _ _ _).eqTrans ?_)
  exact tuple_append _ _ _ _ _ _ _ _ _ _ _ hw hv

/-- Each top digit gives one block, with all lower digits varying freely. -/
theorem tuple_sum_succ (g : PTm 2) (q F R S N L M y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetSum (tupleBody g) q F N (pw M (succ L)) (tupleData q F R S N (succ L) M y) ≐
      jetMul q F R S N
        (jetSum (tupleBody g) q F N (pw M L) (tupleData q F R S N L M y))
        (jetSum g q F N M (pairT L y)) := by
  ipra_rw [pw_succ] using [subst_jetSum]
  refine .eqTrans ?_ (jet_mul_sum _ _ _ _ _ _ _ _ _ hq).eqSymm
  refine jet_sum_blocks _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hv] with [hq,hF] using [subst_tupleData,subst_leftData,subst_jetSum,pw]
  refine .eqTrans ?_ (left_at _ _ _ _ _ _ _ _ _).eqSymm
  exact tuple_block _ _ _ _ _ _ _ _ _ _ hq hF hv

#print axioms tuple_sum_zero
#print axioms tuple_sum_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
