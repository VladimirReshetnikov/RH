import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedComparatorHarmonicCutoff
import IPRADerivations.Core.Pigeonhole

/-! The two logarithm meshes pay for all active prime-power rows. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronLogPayment

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open GammaEulerConstantName (mesh)
open PrimePowerCutoffTable (retainedCount cutoffTable)
open RetainedComparatorHarmonicCutoff (rowErrorNumerator rowErrorDenominator)
open RetainedPrimePowerIndexBijection (compact_row_roundtrip densePosition subst_densePosition)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def boundedRowIndex : PTm 2 :=
  rem (sndT (entry (fstT (var 1)) (var 0))) (sndT (var 1))

private theorem bounded_row_at (R Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 boundedRowIndex i (pairT R Y) ≐ rem (sndT (entry R i)) Y := by
  simp only [inst2,boundedRowIndex,rem,subst_ap2,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] rem (sndT (entry (fstT (pairT R Y)) i)) (sndT (pairT R Y)) ≐
    rem (sndT (entry R i)) Y
  ipra_congr (rem (sndT (entry (var 0) (var 1))) (var 2) : PTm 3)
    with [fst_pair R Y,.eqRefl i,snd_pair R Y] using [rem,subst_entry]

/-- Each live compact row has a distinct dense index at most `y`. -/
theorem retained_count_le_succ (y : PTm n) : Γ ⊢[PRAAx] le (retainedCount y) (succ y) := by
  let R := cutoffTable y
  let Y := succ y
  let z := pairT R Y
  have range : Γ ⊢[PRAAx] Permutation.rangeAll boundedRowIndex Y z := by
    refine .allI ?_
    have read := bounded_row_at (Γ := Γ.map Fm.shift) (Syn.shift R) (succ (Syn.shift y)) (var 0)
    simpa only [z,Y,Syn.shift,subst_pairT,PTm.subst_succ] using
      (lt_congr read.eqSymm (.eqRefl _) (rem_lt' (Common.succ_pos (Syn.shift y)) _))
  let i := Pigeonhole.phpI boundedRowIndex Y z
  let j := Pigeonhole.phpJ boundedRowIndex Y z
  let H := lt Y (retainedCount y)
  let Δ := H :: Γ
  have hit := Pigeonhole.pigeonhole range
  refine .orE (lt_or_le Y (retainedCount y)) ?_ Prf.hyp0
  have hij : Δ ⊢[PRAAx] lt i j := hit.andE₁.wk
  have hj : Δ ⊢[PRAAx] lt j (retainedCount y) := lt_of_le_of_lt hit.andE₂.andE₁.wk Prf.hyp0
  have hi := lt_of_le_of_lt (le_of_lt hij) hj
  have ir := compact_row_roundtrip y i hi
  have jr := compact_row_roundtrip y j hj
  have ri := (bounded_row_at (Γ := Δ) R Y i).eqTrans
    (rem_small (Common.succ_pos y) (Common.lt_succ_of_le ir.andE₁))
  have rj := (bounded_row_at (Γ := Δ) R Y j).eqTrans
    (rem_small (Common.succ_pos y) (Common.lt_succ_of_le jr.andE₁))
  have eq := ri.eqSymm.eqTrans (hit.andE₂.andE₂.wk.eqTrans rj)
  have pos : Δ ⊢[PRAAx] densePosition y (sndT (entry R i)) ≐ densePosition y (sndT (entry R j)) := by
    ipra_congr (densePosition (var 0) (var 1) : PTm 2) with [.eqRefl y,eq] using [subst_densePosition]
  have same := ir.andE₂.andE₂.andE₁.eqSymm.eqTrans (pos.eqTrans jr.andE₂.andE₂.andE₁)
  exact le_lt_absurd _ (le_congr (.eqRefl j) same.eqSymm (le_refl j)) hij

/-- Both meshes dominate the active count, so their retiming charge is
at most three units on the row denominator. -/
theorem retained_log_mesh_payment (p y X D : PTm n)
    (hmesh : Γ ⊢[PRAAx] le (succ y) (mesh p))
    (hcount : Γ ⊢[PRAAx] le (retainedCount y) D) :
    Γ ⊢[PRAAx] le (retainedCount y*rowErrorNumerator p X D) (num 3*rowErrorDenominator p X D) := by
  let K := retainedCount y
  let P := mesh p
  let M := harmonicDyadicMesh X D
  have kp : Γ ⊢[PRAAx] le K P := le_trans (retained_count_le_succ y) hmesh
  have km : Γ ⊢[PRAAx] le K M := le_trans hcount (le_of_eq_add
    (d := D+two*succ (blog (pw X D))) (by unfold M; ipra_ring))
  have hP := mul_le_mul_right P km
  have hM := mul_le_mul_right M kp
  have sum : Γ ⊢[PRAAx] le (K*(P+M)) (two*(P*M)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ hP hM)
  have paid : Γ ⊢[PRAAx] le (K*rowErrorNumerator p X D) (num 130*(P*M)) :=
    le_congr (by change _ ⊢[PRAAx] num 65*(K*(P+M)) ≐ K*(num 65*(P+M)); ipra_ring)
      (by ipra_ring) (mul_le_mul_left (num 65) sum)
  have extra : Γ ⊢[PRAAx] le (num 130*(P*M)) (num 3*rowErrorDenominator p X D) :=
    le_of_eq_add (d := num 62*(P*M)) (by
      change _ ⊢[PRAAx] num 3*(num 64*(P*M)) ≐ num 130*(P*M)+num 62*(P*M)
      ipra_ring)
  exact le_trans paid extra

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronLogPayment
