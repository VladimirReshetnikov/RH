import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTransport
import IPRADerivations.Combinatorics.WeightedTests.MatrixFrameLaws
import IPRADerivations.Combinatorics.WeightedTests.MatrixRowPayload

/-! # The two split frames on the common matrix enumeration

Both actions use the same label and relative rank. Their frame
payload also carries the number of paired coordinates and the
norm parameter in the middle block. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open Slots

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j g h : PTm n}

def frameData (q p d f r N : PTm n) := pairT (args q p d f) (pairT r N)
ipra_subst frameData [subst_args]

def firstFrame := extendRows firstAction
def secondFrame := extendRows secondAction

theorem first_frame (d f r N : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    FrameLaws Γ (permutation true) firstFrame (total q p d f) q d f (args q p d f)
      (frameData q p d f r N) := by
  have pos := le_trans Common.one_le_two hq
  have id := firstRows_neutral hq hp (lookup_zero d f hq hp)
  exact frame_laws hq (total_pos d f hq hp) (relative_range d f hq hp)
    (extended_neutral (pairT r N) pos id) (extended_transports _ pos (first_transports d f hq hp))

theorem second_frame (d f r N : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    FrameLaws Γ (permutation true) secondFrame (total q p d f) p d f (args q p d f)
      (frameData q p d f r N) := by
  have pos := le_trans Common.one_le_two hp
  have id := secondRows_neutral hq hp (lookup_zero d f hq hp)
  exact frame_laws hp (total_pos d f hq hp) (relative_range d f hq hp)
    (extended_neutral (pairT r N) pos id) (extended_transports _ pos (second_transports d f hq hp))

#print axioms first_frame
#print axioms second_frame

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
