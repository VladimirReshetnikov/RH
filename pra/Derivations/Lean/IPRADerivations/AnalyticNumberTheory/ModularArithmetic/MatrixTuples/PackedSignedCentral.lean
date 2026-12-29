import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceDifferenceSums

/-! # Signed differences of central tables on packed units

The signed table may encode each difference by any representative
of the same rational value. The two actions can have different
dimensions, test matrices and normalization factors. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 20600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open LeanProofs.IPRA.Analysis
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_subtract_congr)
open RationalMatrixAverages (traceDifferenceWeights subst_traceDifferenceWeights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W P Q : PTm 2} {q m w x y : PTm n}

theorem traceDifferenceWeights.central (hq : Γ ⊢[PRAAx] le one q)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W P Q (size q m m) w x y)
    (pos : Γ ⊢[PRAAx] centralUnits P q m x)
    (neg : Γ ⊢[PRAAx] centralUnits Q q m y) :
    Γ ⊢[PRAAx] centralUnits W q m w := by
  unfold centralUnits centralUnitRow
  ipra_enter [hx,tx,hz,tz] with [hq,diff,pos,neg] using [subst_traceDifferenceWeights,
    subst_centralUnits,subst_size,subst_frameTest,subst_rationalEq,subst_inst2,subst_mul]
  have e := rationalEq_subtract_congr (centralUnits_at pos hx tx hz tz) (centralUnits_at neg hx tx hz tz)
  exact rationalEq_trans (RationalMatrixAverages.traceDifferenceWeights.atIndex diff (mul_lt _ _ _ _ _ hq))
    (rationalEq_trans e (rationalEq_symm
      (RationalMatrixAverages.traceDifferenceWeights.atIndex diff (mul_lt _ _ _ _ _ hq))))

theorem traceDifferenceWeights.centralActions {A B : PTm 2} {c F d c' G r : PTm n}
    (hq : Γ ⊢[PRAAx] le one q)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W (traceTable A) (traceTable B) (size q m m) w
      (actionArgs c F d x) (actionArgs c' G r y))
    (act : Γ ⊢[PRAAx] multiplicativeAction A q m d x)
    (comm : Γ ⊢[PRAAx] commutingTest A q m d x F)
    (act' : Γ ⊢[PRAAx] multiplicativeAction B q m r y)
    (comm' : Γ ⊢[PRAAx] commutingTest B q m r y G) :
    Γ ⊢[PRAAx] centralUnits W q m w :=
  traceDifferenceWeights.central hq diff (traceTable.central c act comm) (traceTable.central c' act' comm')

#print axioms traceDifferenceWeights.central
#print axioms traceDifferenceWeights.centralActions

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
