import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAmplitudeMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFilteredAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFilteredModels

/-! # Two model estimates from a shared action on the retained ranks

Use one family of matrices for both coordinate tests. The two
restricted characters use opposite identity fibers. The error
estimates each sum over a single coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open RationalIndependentColumns (isometries)
open RationalSymmetricFactorization (symmetric positivePivots)
open Regular (filteredAction both_filtered_rows amplitudeRows filteredTranslations rawEstimate
  filtered_action_of_amplitudes filtered_amplitudes_of_translations)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U K rev : PTm 2}
variable {q p d f G H A m s b x u v : PTm n}

def pairTests (D : ProjectionData n) (U K : PTm 2) (q p d f G H A m s b x u v : PTm n) :=
  filteredAction zero U D.model K q p d f H A m s x D.modelArg u v ⋏
    D.levelEstimate false U K q p d f G H A m s b x u ⋏
    D.levelEstimate true U K q p d f G H A m s b x v

/-- Use the two translations of the raw amplitudes in place of
intertwining on the ambient space. -/
theorem pair_of_amplitudes (D : ProjectionData n) {W : PTm 2} {w : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hpiv : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (r : Γ ⊢[PRAAx] amplitudeRows U W G H A m s (total q p d f) x w)
    (h : Γ ⊢[PRAAx] filteredTranslations W D.model K q p d f H s w D.modelArg u v)
    (left : Γ ⊢[PRAAx] rawEstimate false W D.model K q p d f H s b w D.modelArg u)
    (right : Γ ⊢[PRAAx] rawEstimate true W D.model K q p d f H s b w D.modelArg v) :
    Γ ⊢[PRAAx] D.pairTests U K q p d f G H A m s b x u v := by
  have amps := filtered_amplitudes_of_translations hq hp gs gp iso act r h
  exact .andI (filtered_action_of_amplitudes gs gp hs hpiv iso amps)
    (.andI (D.level_of_amplitudes hq hp r left) (D.level_of_amplitudes hq hp r right))

theorem sample_pair (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ku : Γ ⊢[PRAAx] neg (inst2 K zero u ≐ zero)) (kv : Γ ⊢[PRAAx] neg (inst2 K zero v ≐ zero))
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hpiv : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (h : Γ ⊢[PRAAx] D.pairTests U K q p d f G H A m s b x u v) :
    let N := total q p d f
    let z := args q p d f
    let R := D.filtered K q p d f u v
    Γ ⊢[PRAAx] R.sampleTests true U (sgB K) G H A m s b N z x v ⋏
      R.sampleTests false U (sgB K) G H A m s b N z x u := by
  unfold pairTests at h
  ipra_rcases h as ⟨law,left,right⟩
  have rows := both_filtered_rows hq hp kv gs gp hs hpiv iso law
  exact .andI (D.filteredTests hq hp ku kv act rows.andE₂ left)
    (D.filteredTests hq hp ku kv act rows.andE₁ right)

#print axioms pair_of_amplitudes
#print axioms sample_pair

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
