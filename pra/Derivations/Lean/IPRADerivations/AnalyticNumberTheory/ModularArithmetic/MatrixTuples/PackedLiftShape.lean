import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDeepLifts

/-! # Canonical rational entries of residue lifts

Every lifted entry is a normalized natural number. This holds
independently of the modulus and range of the input code. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 16700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.Table (subst_cell)
open RationalMatrixAlgebra (wellFormedRect subst_wellFormedRect wellFormedRow wellFormed_congr)
open RationalNormalForm (normalize_well_formed subst_wellFormed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem wellFormed_rationalLift (q m t R : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (rationalLift q m t R) m t := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi,hj] using [subst_cell,subst_wellFormed,subst_rationalLift]
  exact wellFormed_congr (rationalLift_at _ _ hi hj)
    (normalize_well_formed (ZT.ofNat _) one (le_refl one))

theorem deepLifts.wellFormed (p a m i : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (inst2 deepLifts i (deepArgs p a m)) m m := by
  ipra_rw [deepLifts_at] using [subst_wellFormedRect]
  exact wellFormed_rationalLift _ _ _ _

#print axioms wellFormed_rationalLift
#print axioms deepLifts.wellFormed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
