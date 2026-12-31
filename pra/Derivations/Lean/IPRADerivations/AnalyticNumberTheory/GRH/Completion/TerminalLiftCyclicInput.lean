import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCappedPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCyclicColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramProducer

/-! # Start a lift at an actual short source column

Convert the cyclic squared norm bound to the rate for the
initial vector, with the same scale J as the subsequent jets. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_conductor)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalArgmin (rationalLE transitive)
open RationalIndependentColumns (columnCap column_cap_at)
open RationalLogarithmRate (absolute_cap scalar_ceiling)
open RationalMatrixAlgebra (identityMat)
open RationalOrthogonalBasis (colVec)
open RationalPositiveDefiniteInverse (quadForm)
open TerminalGainCofinalSource (data geometry)
open TerminalGramProducer (ratio)
open TerminalRateCeiling (top bottom)
open TerminalRateCyclicSourceCap (cofinal cyclicCap inputPrice)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B M L J : PTm 1)

def weight := levelPower (fullCount s.leftModulus x)*fact L

def rate := initial x J (weight s x L) (inputPrice s x t M L).pos

theorem cyclic_bound (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (horizon : Γ ⊢[PRAAx] le (M*succ (data s x t B zero).base) L) (hj : Γ ⊢[PRAAx] le one J) :
    let a := rate s x t M L J
    Γ ⊢[PRAAx] rationalLE (cyclicCap s x t) (ratio (top J a) (bottom J a)) := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have hx := (geometry s x t B zero srcF srcG places hB).andE₁
  have pos := (fixed_conductor s x t srcF srcG places).andE₁
  have e := Common.one_le_mul _ _ Common.one_le_two (totient_positive _ pos)
  have hd : Γ ⊢[PRAAx] le one (weight s x L) := Common.one_le_mul _ _ e (factorial_positive L)
  have cost := (cofinal s x t B zero M L srcF srcG large hB hM horizon).andE₂
  exact scalar_ceiling hj (absolute_cap (cyclicCap s x t))
    (input_bound (le_trans (by ipra_le!) hx) hj hd cost)

theorem initial_column {Y m k j : PTm 1}
    (cap : Γ ⊢[PRAAx] columnCap (identityMat m) Y m k (cyclicCap s x t))
    (hj : Γ ⊢[PRAAx] lt j k)
    (bound : let a := rate s x t M L J
             Γ ⊢[PRAAx] rationalLE (cyclicCap s x t) (ratio (top J a) (bottom J a))) :
    let a := rate s x t M L J
    Γ ⊢[PRAAx] rationalLE (quadForm (identityMat m) (colVec Y m j) m)
      (ratio (top J a) (bottom J a)) :=
  transitive (column_cap_at cap hj) bound

#print axioms cyclic_bound
#print axioms initial_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
