import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIdentityRow
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAxisModel

/-! # The identity in both Bessel models

The origin lies on the unipotent support and the chain phase is
zero there. Both versions of the character therefore preserve
the real diagonal of the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorRank factor_zero)
open Dilation (slot phase subst_slot subst_phase)
open GaussianMatrixEnergy (identityRow identityRow_zero identity_diagonal realified subst_realified
  subst_withRealDiagonal)
open GaussianRationalNaturalScale (natural_point_one)
open GaussianRationalSyntheticDivision (qone)
open RationalMatrixAlgebra (identityMat matEq subst_matEq)
open SpreadClassMass (unit_hit subst_unitPhase)
open SpreadDualVolume (dimension upper)
open SpreadKrylov (cut_before subst_cut)
open SpreadSingular (field toGroup toGroup_read subst_toGroup groupFactor factor_field subst_groupWord)
open Rows (rankPhase phase_zero slot_of_pure pure_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f : PTm n}

theorem diagonal_origin (reference : Bool) (f a : PTm n)
    (hp : Γ ⊢[PRAAx] field p (dimension r k)) :
    Γ ⊢[PRAAx] diagonalValueAt reference p r k f a (toGroup p (dimension r k) f zero) ≐ fstT qone := by
  have hn := Tuple.total_pos (dimension r k) f hp.andE₁
  have w := (toGroup_read hp hn).andE₂
  have pos := slot_of_pure hp.andE₁ hn (pure_zero r k f hp.andE₁)
  have z := phase_zero r k f hp.andE₁
  unfold rankPhase at z
  cases reference
  · change Γ ⊢[PRAAx] fstT (sampledAt p r k f a _) ≐ _
    dsimp only [sampledAt]
    ipra_rw [w,z] using [subst_fstT,subst_cut,subst_slot,subst_sample,subst_phase]
    exact congrFst ((cut_before _ _ pos).eqTrans
      ((sample_zero p a (le_trans Common.one_le_two hp.andE₁)).eqTrans natural_point_one))
  change Γ ⊢[PRAAx] fstT (rationalAt p r k f _) ≐ _
  dsimp only [rationalAt]
  ipra_rw [w] using [subst_fstT,subst_cut,subst_slot,subst_unitPhase,subst_phase]
  exact congrFst ((cut_before _ _ pos).eqTrans
    ((unit_hit _ _ _ hp.andE₁ z).eqTrans natural_point_one))

theorem axisValue_origin (side reference : Bool) (f a : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k)) :
    Γ ⊢[PRAAx] axisValue side reference q p r k f a zero ≐ fstT qone := by
  unfold axisValue groupFactor
  ipra_rw [factor_zero side _ f hq.andE₁ hp.andE₁] using [subst_diagonalValueAt,subst_toGroup]
  exact diagonal_origin reference f a (factor_field side hq hp)

theorem axisModel_origin (side reference : Bool) (T : PTm 2) (f s t a : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k)) :
    let x := axisData q p r k f s (pairT s t) a
    let T₀ := inst2 (axisModel side reference (identityRow T)) zero x
    Γ ⊢[PRAAx] matEq (realified T₀ s s) (identityMat (s*two)) (s*two) (s*two) := by
  have hit := factor_zero (!side) (dimension r k) f hq.andE₁ hp.andE₁
  have row := axisModel_hit side reference (identityRow T) s (pairT s t) a hit
  dsimp only
  ipra_rw [row,identityRow_zero,axisValue_origin side reference f a hq hp] using [subst_matEq,
    subst_realified,subst_withRealDiagonal]
  exact identity_diagonal s

#print axioms diagonal_origin
#print axioms axisValue_origin
#print axioms axisModel_origin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
