import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRightProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentInverse

/-! # Symmetry of the rational unipotent average -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorRank factor_lt factor_zero factor_move permutation subst_factorRank)
open Dilation (slot)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalProjectedEnergy.Regular (inverseRow inverseValues rightKernel_symmetric)
open RationalSymmetricFactorization (symmetric)
open SpreadClassMass (unit_hit unit_miss)
open SpreadDualVolume (dimension upper subst_dimension)
open SpreadSingular (field subst_field factor_field toGroup)
open Rows (rankPhase pure pure_partner phase_partner_zero pure_of_slot slot_of_pure)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f g h : PTm n}

private theorem inverse_pure (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (inv : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g h ≐ zero)
    (a : Γ ⊢[PRAAx] pure q r k f g) :
    Γ ⊢[PRAAx] rationalAt q r k f (toGroup q (dimension r k) f g) ≐
      rationalAt q r k f (toGroup q (dimension r k) f h) := by
  have hq := e.andE₁
  have b := pure_partner hq hg hh inv a
  refine (rationalAt_pure e hg a).eqTrans (Prf.eqTrans ?_ (rationalAt_pure e hh b).eqSymm)
  ipra_cases eq_or_ne (rankPhase q r k f g) zero as [yes,no] with [hq,hg,hh,inv,a,b]
  · exact (unit_hit _ _ _ hq yes).eqTrans
      (unit_hit _ _ _ hq (phase_partner_zero hq hg hh inv a b yes)).eqSymm
  have rev := Tuple.cyclic_zero hq hg hh inv
  exact (unit_miss _ _ _ no).eqTrans (unit_miss _ _ _
    (.impI (no.wk.impE (phase_partner_zero hq.wk hh.wk hg.wk rev.wk b.wk a.wk .hyp0)))).eqSymm

theorem rationalAt_inverse (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (inv : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g h ≐ zero) :
    Γ ⊢[PRAAx] rationalAt q r k f (toGroup q (dimension r k) f g) ≐
      rationalAt q r k f (toGroup q (dimension r k) f h) := by
  let pos := fun x => slot q r k f (Tuple.code q (dimension r k) f x)
  let size := pw q (upper r k*f)
  ipra_cases lt_or_le (pos g) size as [hit,miss] with [e,hg,hh,inv]
  · exact inverse_pure e hg hh inv (pure_of_slot e.andE₁ hit)
  ipra_cases lt_or_le (pos h) size as [hit,outside] with [e,hg,hh,inv,miss]
  · exact (inverse_pure e hh hg (Tuple.cyclic_zero e.andE₁ hg hh inv) (pure_of_slot e.andE₁ hit)).eqSymm
  exact (rationalAt_miss e hg miss).eqTrans (rationalAt_miss e hh outside).eqSymm

theorem axisValue_inverse (side : Bool)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Simultaneous.total q p (dimension r k) f))
    (inv : Γ ⊢[PRAAx] inst2 (permutation false) h (pairT g (Simultaneous.args q p (dimension r k) f)) ≐ zero) :
    Γ ⊢[PRAAx] axisValue side true q p r k f zero g ≐ axisValue side true q p r k f zero h := by
  have v := factor_move side false hq.andE₁ hp.andE₁ hg hh
  ipra_rw [inv] at v using [subst_factorRank]
  have pair := v.eqSymm.eqTrans (factor_zero side _ _ hq.andE₁ hp.andE₁)
  exact congrFst (rationalAt_inverse (factor_field side hq hp) (factor_lt side hq.andE₁ hp.andE₁ hg)
    (factor_lt side hq.andE₁ hp.andE₁ hh) pair)

theorem average_symmetric (f : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k)) :
    Γ ⊢[PRAAx] symmetric (averageKernel q p r k f) (Simultaneous.total q p (dimension r k) f) := by
  apply rightKernel_symmetric hq.andE₁ hp.andE₁
  unfold inverseValues inverseRow
  ipra_enter [hg,hh,inv] with [hq,hp] using [subst_field,subst_dimension,Simultaneous.subst_total,
    Simultaneous.subst_args,subst_averageData,subst_inst2,subst_rationalEq]
  have l := axisValue_inverse false hq hp hg hh inv
  have r := axisValue_inverse true hq hp hg hh inv
  exact rationalEq_of_eq ((averageCoeff_at _ _ _ _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (multiply_congr l r)).eqTrans (averageCoeff_at _ _ _ _ _ _).eqSymm))

#print axioms rationalAt_inverse
#print axioms average_symmetric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
