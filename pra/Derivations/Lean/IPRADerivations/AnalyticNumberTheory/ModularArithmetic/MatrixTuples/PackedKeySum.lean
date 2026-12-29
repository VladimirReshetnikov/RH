import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMaps

/-! # Unfiltered sums at the two frame indices

The sum at a fixed index uses the frame, the precision and the
signed weights. Changing the selected cell or the prototype list
does not change that sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 22800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (row_entry row_body_at)
open RationalArithmetic (subst_select)
open RationalFiberSum (grouped grouped_at send_at)
open RationalKernel (sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def keySum (t W : PTm 2) (p a m h z w k : PTm n) :=
  inst2 (grouped t (rawWeight W)) k
    (pairT (keyCount p a m h) (keyArgs p a m h z zero zero zero w))

ipra_subst keySum [subst_inst2,subst_pairT,subst_keyCount,subst_keyArgs]

private theorem keySum_at (t W : PTm 2) (p a m h z j L x w k : PTm n)
    (tag : Γ ⊢[PRAAx] Fm.all (inst2 t (var 0) (Syn.shift (keyArgs p a m h z j L x w)) ≐
      inst2 t (var 0) (Syn.shift (keyArgs p a m h z zero zero zero w)))) :
    Γ ⊢[PRAAx] inst2 (grouped t (rawWeight W)) k
        (pairT (keyCount p a m h) (keyArgs p a m h z j L x w)) ≐
      keySum t W p a m h z w k := by
  refine (grouped_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (grouped_at _ _ _ _ _).eqSymm)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_keyArgs,subst_inst2,subst_pairT]
  rw [← row_body_at,← row_body_at]
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm)
  rw [send_at,send_at]
  have eq := tag.allOpen
  simp only [Syn.shift,subst_keyArgs,PTm.subst_zero] at eq
  ipra_rw [eq.wk,rawWeight_at,rawWeight_at] using [subst_select,subst_eqb]

theorem sourceTag_sum (W : PTm 2) (p a m h z j L x w k : PTm n) :
    Γ ⊢[PRAAx] inst2 (grouped sourceTag (rawWeight W)) k
        (pairT (keyCount p a m h) (keyArgs p a m h z j L x w)) ≐
      keySum sourceTag W p a m h z w k := by
  refine keySum_at _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [] using [subst_keyArgs,subst_inst2]
  ipra_rw [sourceTag_at,sourceTag_at]

theorem targetTag_sum (W : PTm 2) (p a m h z j L x w k : PTm n) :
    Γ ⊢[PRAAx] inst2 (grouped targetTag (rawWeight W)) k
        (pairT (keyCount p a m h) (keyArgs p a m h z j L x w)) ≐
      keySum targetTag W p a m h z w k := by
  refine keySum_at _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [] using [subst_keyArgs,subst_inst2]
  ipra_rw [targetTag_at,targetTag_at]

#print axioms sourceTag_sum
#print axioms targetTag_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
