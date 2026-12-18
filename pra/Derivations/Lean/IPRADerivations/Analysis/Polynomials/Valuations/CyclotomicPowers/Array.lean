import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Rows
import IPRADerivations.Analysis.Polynomials.Valuations.ClippedFamily

/-!
# The array for a different power in each row

A row is specified by its coefficients X, its valuation target T,
and an exponent J. All columns use the same root before taking powers.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open CyclotomicAverage (args subst_args clipped clipped_at score raw)
open private valInst3 valSwapInnerR_eval valSwapInnerC_eval valSwapOuterL_eval
  from IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T J : PTm 2} {p U m H h N z K M C i k : PTm n}

def powers (J : PTm 2) (z K M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    le one (inst2 J (var 0) (Syn.shift z)) ⋏ le (inst2 J (var 0) (Syn.shift z)) (Syn.shift M))
ipra_subst powers [subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem powers_at (j : Γ ⊢[PRAAx] powers J z K M) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] le one (inst2 J k z) ⋏ le (inst2 J k z) M := by
  ipra_specialize j at k as e with [hk] using [powers,subst_inst2]
  exact e

private def row (X T J : PTm 2) (p U m H h N z k : PTm n) :=
  rowData p U m H h N (inst2 X k z) (inst2 J k z) (inst2 T k z)
ipra_subst row [subst_rowData,subst_inst2]

private def column (X T J : PTm 2) (p U m H h N z k i : PTm n) :=
  inst2 clipped i (row X T J p U m H h N z k)
ipra_subst column [subst_inst2,subst_row]

def array (X T J : PTm 2) : PTm 3 :=
  let a := fstT (var (n := 3) 2)
  let b := sndT (var (n := 3) 2)
  column X T J (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a))
    (sndT (sndT a)) (fstT (fstT b)) (sndT (fstT b)) (sndT b) (var 0) (var 1)

private theorem array_at (X T J : PTm 2) (p U m H h N z k i : PTm n) :
    Γ ⊢[PRAAx] valInst3 (array X T J) k i (args p U m H h N z) ≐
      column X T J p U m H h N z k i := by
  ipra_eval [valInst3,array,args,subst_column]

def rows (X T J : PTm 2) (p U m H h N z K M : PTm n) :=
  valSum (valSwapOuterL (array X T J)) K (pairT (width p h M) (args p U m H h N z))
ipra_subst rows [subst_valSum,subst_args,subst_width]

def cost (X T J : PTm 2) (p U m H h N z K i : PTm n) :=
  valSum (valSwapInnerC (array X T J)) K (pairT i (args p U m H h N z))
ipra_subst cost [subst_valSum,subst_args]

def select (X T J : PTm 2) (p U m H h N z K M : PTm n) :=
  ClippedFamily.select (array X T J) K (width p h M) (args p U m H h N z)
ipra_subst select [ClippedFamily.subst_select,subst_width,subst_args]

theorem row_at (X T J : PTm 2) (p U m H h N z k M : PTm n) :
    Γ ⊢[PRAAx] valEq (inst2 (valSwapOuterL (array X T J)) k (pairT (width p h M) (args p U m H h N z)))
      (valSum clipped (width p h M) (rowData p U m H h N (inst2 X k z) (inst2 J k z) (inst2 T k z))) := by
  refine valEq_trans (valEq_of_eq (valSwapOuterL_eval _ _ _ _)) (valSum_congr _ _ _ _ _ ?_)
  ipra_enter [hi] using [subst_valEq,subst_inst2,subst_args,subst_rowData]
  exact valEq_of_eq ((valSwapInnerR_eval _ _ _ _).eqTrans (array_at _ _ _ _ _ _ _ _ _ _ _ _))

theorem cost_at (X T J : PTm 2) (p U m H h N z k i : PTm n) :
    Γ ⊢[PRAAx] inst2 (valSwapInnerC (array X T J)) k (pairT i (args p U m H h N z)) ≐
      valClip (inst2 T k z) (valFin one one)
        (score p (turn p U m (inst2 J k z)) m H (down p h (inst2 J k z)) N (inst2 X k z) zero i) :=
  (valSwapInnerC_eval _ _ _ _).eqTrans ((array_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (clipped_at _ _ _ _ _ _ _ _ _ _))

theorem recover (hC : Γ ⊢[PRAAx] le two C) (fin : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] valLE (cost X T J p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)))
    (hk : Γ ⊢[PRAAx] lt k K) :
    let j := inst2 J k z
    let v := raw p (turn p U m j) m H (down p h j) N (inst2 X k z) i
    let w := inst2 (valSwapInnerC (array X T J)) k (pairT i (args p U m H h N z))
    Γ ⊢[PRAAx] valLE v w ⋏ valLE w (valAdd (inst2 T k z) (valFin one C)) := by
  have b : Γ ⊢[PRAAx] valLE
      (inst2 (valSwapInnerC (array X T J)) k (pairT i (args p U m H h N z)))
      (valAdd (inst2 T k z) (valFin one C)) := by
    refine ClippedFamily.row_le fin ?_ a hk
    ipra_enter [hj] using [subst_valLE,subst_inst2,subst_args]
    ipra_rw [cost_at] using [subst_valLE]
    exact valClip_lower _ _ _
  have f := valIsFin_of_valLE_fin (valSum_le_of_mem _ _ hk) fin
  exact .andI (valLE_trans (valAdd_le_left _ _) (ClippedFamily.recover hC f b
    (cost_at X T J p U m H h N z k i))) b

#print axioms powers_at
#print axioms row_at
#print axioms cost_at
#print axioms recover

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
