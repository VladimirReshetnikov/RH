import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetPrice

/-! A bound on the actual rational correlation gives an integer panel inequality at the original denominator. Multiplication by the comparison factor is proved by accumulating the same represented real part. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadRealTrace (reads subst_reads change_read accumulate)
open SpreadPositiveWeight (coefficient coefficient_read)
open SpreadPositiveType (weight)
open SpreadTranslatedUnitary (recorded)
open SpreadTranslatedMoment (fourth)
open SpreadGramEntries (Coordinates)
open SpreadLinkYoung (clear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multiplied (j x a D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] reads x (ZT.ofNat a) D) :
    Γ ⊢[PRAAx] reads (qmul (naturalPoint j) x) (ZT.ofNat (j*a)) D := by
  refine change_read ((constant_sum x j).eqTrans (natScale_as_product j x)) ?_
    (accumulate constantBody (ZB.ofNat (var 1)) j x a D hd ?_)
  · rw [ZB.toZ_sum_ofNat,ZT.toZ_ofNat,natEq (sum_const_param j a)]
  · ipra_enter [_hi] with [e] using [subst_reads]
    simpa [ZB.ofNat,ZB.val,ZT.ofNat,inst2,constantBody] using e

theorem clear_weight (C : Coordinates) (S : PTm 3) (G M d y R g j B : PTm n)
    (a : Γ ⊢[PRAAx] recorded C S G M d y R)
    (hd : Γ ⊢[PRAAx] le one d) (hg : Γ ⊢[PRAAx] lt g G)
    (bound : Γ ⊢[PRAAx] positive (qsub (naturalPoint B)
      (qmul (naturalPoint j) (weight S M d g y)))) :
    Γ ⊢[PRAAx] le (j*inst2 (coefficient C) g y) (B*fourth R) := by
  unfold recorded at a
  ipra_rcases a as ⟨size,target,width,hR,panel⟩
  have sq := Common.one_le_mul R R hR hR
  have den := Common.one_le_mul _ _ sq sq
  have t := coefficient_read C S G M d y R g size target width hR panel hd hg
  exact clear _ _ _ _ den (multiplied j _ _ _ den t) bound

#print axioms multiplied
#print axioms clear_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
