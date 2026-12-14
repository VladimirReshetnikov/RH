import IPRADerivations.Algebra.FiniteSeries.SingleSlot
import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # A sum of finite series supported at one index -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def vanishesOff (f : PTm 2) (q F N t x j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (Syn.shift j ≐ var 0) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))
omit [Coefficients] in
ipra_subst vanishesOff [subst_inst2,subst_jetZero,Syn.subst_shift,Syn.shift_subst]

private theorem delta_slice (f : PTm 2) (q F N t x j i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j t) (hi : Γ ⊢[PRAAx] lt i N)
    (off : Γ ⊢[PRAAx] vanishesOff f q F N t x j) :
    Γ ⊢[PRAAx] coeffSum (jetSlice f) q F t (pairT i x) ≐
      coeffAdd q F (coeffZero q F) (inst2 (jetSlice f) j (pairT i x)) := by
  refine fold_single_slot _ _ _ _ _ _ hq hj ?_
  ipra_enter [hk,ne] with [hi] using [subst_pairT]
  unfold vanishesOff at off
  have hz := (off.allOpen.wk2.impE hk).impE ne
  exact (jet_slice_at _ _ _ _).eqTrans ((entry_congr hz (.eqRefl _)).eqTrans (jet_zero_at _ _ _ _ hi))

/-- Adding zero reduces the surviving table even when its entries are arbitrary. -/
theorem jet_sum_delta (f : PTm 2) (q F N t x j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j t)
    (off : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (Syn.shift j ≐ var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ jetZero (Syn.shift q) (Syn.shift F) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetSum f q F N t x ≐ jetAdd q F N (jetZero q F N) (inst2 f j x) := by
  change Γ ⊢[PRAAx] vanishesOff f q F N t x j at off
  apply sequence_congr_bounded (jetSumBody f) jetAddBody
  ipra_enter [hi] with [hq,hj,off] using [subst_jetSumData,subst_jetAddData,subst_jetZero,
    subst_inst2,subst_vanishesOff]
  refine (jet_sum_body _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (delta_slice _ _ _ _ _ _ _ _ hq hj hi off).eqTrans
    (sum_congr _ _ (jet_zero_at _ _ _ _ hi).eqSymm (jet_slice_at _ _ _ _))

#print axioms jet_sum_delta

end LeanProofs.IPRA.Algebra.FiniteSeries
