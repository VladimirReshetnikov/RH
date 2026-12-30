import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexZeroCost

/-! # A unit graph divisor for the selected orbit

When the local restrictions cost zero, one clears the entire
greedy selection. This uses the same translated blocks, measurement
and number of steps as the rank calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 45600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra

open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalGraphColumns (divisor divisor_pos)
open RationalLocalClearing (greedy_divisor)
open SpreadColumnBasis (source_room)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (placeCount_positive)

theorem selected_divisor_one {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)
    (free : w.src.tests.level.cost = zero) (prec : w.src.tests.aug.precision = zero)
    (hq : Γ ⊢[PRAAx] le one S.leftModulus) (h : Γ ⊢[PRAAx] w.orbitData S t D) :
    Γ ⊢[PRAAx] divisor (w.selectedW S t D) w.maps.rows (w.selectedRank S t D) ≐ one := by
  let b := w.maps
  let τ := w.scheduledSteps S t D
  dsimp only [orbitData,basicData,sourceShape,matrixData] at h
  ipra_rcases h as ⟨basic,shape,maps⟩
  ipra_rcases basic as ⟨_,_,sym,piv,hN,_⟩
  ipra_rcases shape as ⟨cell,occupied,hk,hh,dim,rows,boxes⟩
  have hf := placeCount_positive S cutoffCoordinate t w.M (level S cutoffCoordinate t D) hq
  have room := source_room cell occupied hk hf hh rows boxes
  have tests := all_budgets_zero b.G free prec dim room maps.andE₂
  have cap := greedy_divisor _ _ b.G _ _ _ _ _ zero one τ sym piv hN (le_refl _)
    (.allI (.impI (zero_le _))) tests
  exact le_antisymm (le_congr (.eqRefl _) (pw_base_one τ) cap.andE₂) (divisor_pos _ _ _)

#print axioms selected_divisor_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
