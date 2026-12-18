import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Profiles

/-!
# The rectangular array of clipped evaluations

Rows index input polynomials, columns index the common grid.
The row sums have already been bounded by adaptive division.
Transposing the finite sum will let us select one column.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open private valInst3 valSwapInnerR_eval valSwapInnerC_eval valSwapOuterL_eval valSwapOuterR_eval
  from IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {X T : PTm 2} {p U m H h N z K j : PTm n}

def column (X T : PTm 2) (p U m H h N z j i : PTm n) :=
  inst2 clipped i (params p U m H h N (inst2 X j z) zero (inst2 T j z))
ipra_subst column [subst_inst2,subst_params]

def array (X T : PTm 2) : PTm 3 :=
  let a := fstT (var (n := 3) 2)
  let b := sndT (var (n := 3) 2)
  column X T (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (sndT b) (var 0) (var 1)

private theorem array_at (X T : PTm 2) (p U m H h N z j i : PTm n) :
    Γ ⊢[PRAAx] valInst3 (array X T) j i (args p U m H h N z) ≐ column X T p U m H h N z j i := by
  ipra_eval [valInst3,array,args,subst_column]

def rows (X T : PTm 2) (p U m H h N z K : PTm n) :=
  valSum (valSwapOuterL (array X T)) K (pairT (pw p h) (args p U m H h N z))
ipra_subst rows [subst_valSum,subst_args]

def cost (X T : PTm 2) (p U m H h N z K i : PTm n) :=
  valSum (valSwapInnerC (array X T)) K (pairT i (args p U m H h N z))
ipra_subst cost [subst_valSum,subst_args]

def select (X T : PTm 2) (p U m H h N z K : PTm n) :=
  valArgmin (valSwapOuterR (array X T)) (pw p h) (pairT K (args p U m H h N z))
ipra_subst select [subst_valArgmin,subst_args]

theorem cost_at (X T : PTm 2) (p U m H h N z j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (valSwapInnerC (array X T)) j (pairT i (args p U m H h N z)) ≐
      valClip (inst2 T j z) (valFin one one) (score p U m H h N (inst2 X j z) zero i) :=
  (valSwapInnerC_eval _ _ _ _).eqTrans
    ((array_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (clipped_at _ _ _ _ _ _ _ _ _ _))

theorem row_at_index (X T : PTm 2) (p U m H h N z j : PTm n) :
    Γ ⊢[PRAAx] valEq (inst2 (valSwapOuterL (array X T)) j (pairT (pw p h) (args p U m H h N z)))
      (total p U m H h N (inst2 X j z) zero (inst2 T j z)) := by
  refine valEq_trans (valEq_of_eq (valSwapOuterL_eval _ _ _ _)) (valSum_congr _ _ _ _ _ ?_)
  ipra_enter [hi] using [subst_valEq,subst_inst2,subst_args,subst_params]
  exact valEq_of_eq ((valSwapInnerR_eval _ _ _ _).eqTrans (array_at _ _ _ _ _ _ _ _ _ _ _))

theorem select_lt (X T : PTm 2) (U m H h N z K : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (select X T p U m H h N z K) (pw p h) :=
  valArgmin_lt _ _ (Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hp) h))

theorem select_le {v : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] valLE (rows X T p U m H h N z K) (valNatMul (pw p h) v)) :
    Γ ⊢[PRAAx] valLE (cost X T p U m H h N z K (select X T p U m H h N z K)) v := by
  have b := valLE_trans (valSum_swap (array X T) K (pw p h) (args p U m H h N z)).andE₂ a
  have c := valArgmin_avg_le _ _ _ (Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hp) h)) b
  exact valLE_trans (valEq_of_eq (valSwapOuterR_eval _ _ _ _)).andE₂ c

#print axioms cost_at
#print axioms row_at_index
#print axioms select_le

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
