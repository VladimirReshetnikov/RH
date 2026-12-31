import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxBinarySamples
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslatedEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTranslation

/-! # Replacing an ordinary translation by a finite representative

The two signed root samples agree at every precision on occupied
addresses. The support tests agree on every address. In particular
the representative's Fourier mean estimates the original indicator. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open OrdinaryTwistParameter (coefficient)
open Ramanujan.TraceBox
  (LevelData workingModulus sameOperators sameTraceSamples same_trace_samples
    translatedOperator translatedArgs positiveBlocks integralA integralB positiveArgs
    representativeEstimate representative_estimate)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumNegativeNorm (sixth)
open TerminalVacuumTracePrograms (traceColumn)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def comparison (f g : PTm 2) (X Y R S : QBody)
    (U V a b d C M x w y s i t j q p : PTm n) (π : QT n) :=
  let P := conductor a b
  let k := a+b+num 3
  let T := coefficient d
  let u := translatedArgs T P U V (sixth a b) (workingModulus P C one M)
  let z := fun r h => point (U*V) P d y k r h
  let test := fun r h => representativeEstimate f g X Y R S traceColumn T P U V (sixth a b)
    C one M x w zero (pairT (phi P) (z r h)) q π
  test s i ⋏ test t j ⋏
    (occupied (U*V) P d y k s i ⋏ occupied (U*V) P d y k t j ⟶
      sameTraceSamples (translatedOperator f g X Y) (translatedOperator f g R S)
        positiveBlocks integralA integralB (U*V*phi P) (U*V) (phi P) P T d C
        (u x) (u w) (positiveArgs P) (z s i) (z t j) p)

theorem compare_translation (f g : PTm 2) (X Y R S : QBody)
    (U V a b d L H M x w y B s i t j q p r n₀ : PTm n) (π : QT n)
    (hc : Γ ⊢[PRAAx] le one (L*H))
    (data : LevelData Γ (coefficient d) (conductor a b) M (a+b+num 3) π)
    (eq : let P := conductor a b
          Γ ⊢[PRAAx] sameOperators f g X Y R S (coefficient d) P U V (sixth a b)
            (workingModulus P (L*H) one M) x w)
    (left : Γ ⊢[PRAAx] commonResult f g X Y U V a b d L H M x y B s i t j q r n₀ π)
    (right : Γ ⊢[PRAAx] commonResult f g R S U V a b d L H M w y B s i t j q r n₀ π) :
    Γ ⊢[PRAAx] comparison f g X Y R S U V a b d (L*H) M x w y s i t j q p π := by
  have atPoint (z : PTm n) := representative_estimate f g X Y R S traceColumn (coefficient d)
    (conductor a b) U V (sixth a b) (L*H) one M (a+b+num 3) x w zero
    (pairT (phi (conductor a b)) z) q π hc (le_refl _) data eq
  refine .andI (atPoint _ right.andE₁) (.andI (atPoint _ right.andE₂.andE₁) (.impI ?_))
  ipra_branch pair
  exact same_trace_samples p (left.andE₂.andE₂.wk.impE pair) (right.andE₂.andE₂.wk.impE pair)

#print axioms compare_translation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
