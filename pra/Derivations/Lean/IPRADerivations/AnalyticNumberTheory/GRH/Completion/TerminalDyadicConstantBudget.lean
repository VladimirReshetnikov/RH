import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicAbsoluteBudget
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeConstantIndex

/-! # One budget for equal lift factors

When each lift uses the same rational factor, the price is independent
of the lift index. Conversely the first index suffices to recover the
scalar inequality whenever there is at least one lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open RationalLogarithmRate (absolutePrice subst_harmonicCeiling)
open RationalSupMetric (subst_numeratorOf subst_denominatorOf)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale allIndices allIndices_of_constant constant_of_allIndices atIndex atIndexZ total)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateHeckeBudget (arch)
open TerminalRateHeckeBudget.ResidualRows (absoluteBudget)

variable {Γ : List (Fm PTm 1)} (z : SourceData) (S : Scale) (P β J Y v y : PTm 1) (A : ZB)

def constantTest :=
  absoluteBudget S P β J Y (quo z.rank two) v (auxiliaryRank cutoffCoordinate)
    (arch (S.U*S.F) z.placeCount z.lifts z.base) y (total S A)

private theorem constant_read :
    absoluteTest z S P β J Y v (Syn.shift y) A =
      allIndices z.lifts ((constantTest z S P β J Y v y A).subst fun _ => sndT (var 0)) := by
  have read : inst2 (Syn.shift y) (fstT (var 0 : PTm 1)) (sndT (var 0)) = atIndex y := by
    unfold inst2 atIndex scalarAt
    rw [Syn.subst_shift]
    congr 1
    funext i
    fin_cases i
    rfl
  dsimp only [absoluteTest]
  rw [read]
  simp only [constantTest,absoluteBudget,Scale.index,atIndex,atIndexZ,scalarAt,absolutePrice,
    ZT.subst_zle,ZT.subst_mul,ZT.subst_add,ZT.subst_sub,ZT.subst_ofNat,subst_harmonicCeiling,
    ↓IntOrder.subst_zabs,subst_numeratorOf,subst_denominatorOf,PTm.subst_mul,PTm.subst_add,
    PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero]

theorem absolute_of_constant (h : Γ ⊢[PRAAx] constantTest z S P β J Y v y A) :
    Γ ⊢[PRAAx] absoluteTest z S P β J Y v (Syn.shift y) A := by
  rw [constant_read]
  exact allIndices_of_constant z.lifts h

theorem constant_of_absolute (hm : Γ ⊢[PRAAx] le one z.lifts)
    (h : Γ ⊢[PRAAx] absoluteTest z S P β J Y v (Syn.shift y) A) :
    Γ ⊢[PRAAx] constantTest z S P β J Y v y A := by
  rw [constant_read] at h
  exact constant_of_allIndices hm h

#print axioms absolute_of_constant
#print axioms constant_of_absolute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift
