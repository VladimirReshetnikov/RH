import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCommonBounds
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeFrames
import IPRADerivations.Combinatorics.WeightedTests.MatrixOriginLine
import IPRADerivations.Combinatorics.WeightedTests.MatrixLineListing

/-! # An exceptional list with vanishing first pairings

For any proposed list of ranks, keep all entries whose inverse preserves
the first line at all places of the first modulus. The identity fills
any other position. The length budget is unchanged. Estimates away
from the list must use the resulting list. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f r j : PTm n}

def lineList (L : PTm 2) := LineFilter.guarded (permutation true) firstFrame L

def lineData (q p d f r N x : PTm n) :=
  LineFilter.data q d f (args q p d f) (frameData q p d f r N) (total q p d f) x
ipra_subst lineData [LineFilter.subst_data,subst_args,subst_frameData,subst_total]

theorem zero_slot (L : PTm 2) (N x R : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] zeroList firstFrame (dualFrame firstFrame) (lineList L) q d j
      (frameData q p d f r N) R (total q p d f) (lineData q p d f r N x) := by
  have laws := first_frame d f r N hq hp
  have pos := total_pos d f hq hp
  have safe := origin_line hq hd laws.identity laws.action pos hj
  exact laws.zero_list hq hr hd pos hj (LineFilter.guarded_lines L x R pos hj safe)

theorem firstZeros_of_list (L : PTm 2) (f N x R : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] firstZeros firstFrame (dualFrame firstFrame) (lineList L) q d f
      (frameData q p d f r N) R (total q p d f) (lineData q p d f r N x) := by
  unfold firstZeros
  ipra_enter [hj] with [hq,hp,hd,hr] using
    [subst_zeroList,subst_frameData,subst_total,subst_lineData]
  exact zero_slot L _ _ _ hq hp hd hr hj

#print axioms firstZeros_of_list

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
