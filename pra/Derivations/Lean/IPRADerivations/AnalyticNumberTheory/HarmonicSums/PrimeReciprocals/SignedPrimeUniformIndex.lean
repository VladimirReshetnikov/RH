import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIndexedResidual
import IPRADerivations.Foundations.SignedUniformColumns

/-! # One weighted prime bound at every index

A uniform family ignores its row index. Reading it at any encoded index
preserves the full signed sum, so a single bound works for every row
without a separate comparison of positive and negative entries. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform uniform_at)
open LeanProofs.IPRA.IntOrder (zle_congr)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value)

variable {Γ : List (Fm PTm 1)} {s : Scale} {R : ZB} {H : ZT 1}

theorem row_uniform {n : ℕ} {Δ : List (Fm PTm n)} (R : ZB) (p y : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((row (uniform R one) one).val p y) ((pull R).val p y) := by
  apply ZT.derive
  rw [row_at,weighted_value,ZT.toZ_mul,ZT.toZ_eq (uniform_at _ _ _ _ _),ZT.toZ_mul]
  have read : (pull R).val p y = R.val p (sndT y) := by
    simp only [pull,ZB.val,inst2_sndB]
  rw [read]
  simp only [ZT.toZ_ofNat,inst2,scalarAt,one,PTm.subst_succ,PTm.subst_zero,Q.mk_one,map_one,
    _root_.one_mul]

theorem total_uniform_index (s : Scale) (R : ZB) :
    Γ ⊢[PRAAx] ZT.eq (total s.index (row (uniform R one) one)) (atIndexZ (total s R)) := by
  apply ZT.derive
  rw [← total_pull]
  unfold total
  apply ZB.toZ_sum_congr
  ipra_enter [_hi]
  apply ZT.derive
  rw [weighted_value,weighted_value,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (row_uniform _ _ _)]

theorem total_uniform_index_le (m : PTm 1) (h : Γ ⊢[PRAAx] zle (total s R) H) :
    indexed Γ m ⊢[PRAAx] zle (total s.index (row (uniform R one) one)) (atIndexZ H) := by
  have old := at_index m h
  rw [ZT.subst_zle] at old
  exact zle_congr (ZT.toZ_eq (total_uniform_index s R)).symm rfl old

#print axioms row_uniform
#print axioms total_uniform_index
#print axioms total_uniform_index_le

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
