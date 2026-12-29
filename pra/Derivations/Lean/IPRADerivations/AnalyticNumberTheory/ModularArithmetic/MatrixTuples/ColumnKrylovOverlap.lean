import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKrylovFixed
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnMixedTransfer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnProjectionRank
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockKrylovStable

/-! # Stability of a Krylov frame at full overlap

The first block is always in a nonempty prefix. Full overlap also
places it in the translated prefix, so the operator acts on the frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size mul subst_mul
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b g i : PTm n}

def orbitHead (p _N b _g i : PTm n) := headIn p b (b*pred i)

def orbitLift (p N b g i : PTm n) :=
  let k := b*i
  let A := tupleWord p N g
  let P := orbitBlocks p N b g i
  let V := kernelBasis p N k (paddedProjection p N b (monus N b) k A P)
  overlapLift p N b k A P V

def orbitAction (p N b g i : PTm n) :=
  frameInverse p (b*i) (b*i) (previousBlocks p b (pred i) (orbitLift p N b g i))

ipra_subst orbitHead [subst_headIn]
ipra_subst orbitLift [subst_overlapLift,subst_kernelBasis,subst_paddedProjection,subst_tupleWord,subst_orbitBlocks]
ipra_subst orbitAction [subst_frameInverse,subst_previousBlocks,subst_orbitLift]

theorem orbitHead_lt (N g : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] lt (orbitHead p N b g i) (size p (b*i) b) :=
  headIn_lt (le_trans Common.one_le_two hp)
    ((congrMul (.eqRefl b) (Common.pos_of_one_le hi)).eqTrans (block_width_succ b (pred i)))

theorem orbitBlocks_head (g : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] le b N) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] PackedRectangle.mul p N (b*i) b (orbitBlocks p N b g i) (orbitHead p N b g i) ≐
      headIn p b (monus N b) := by
  unfold orbitHead
  ipra_rw [Common.pos_of_one_le hi,pred_succ] using [subst_mul,subst_orbitBlocks,subst_headIn]
  exact blockKrylov_first (tupleWord p N g) (pred i) hp hb

theorem orbitBlocks_stable (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hi : Γ ⊢[PRAAx] le one i)
    (f : Γ ⊢[PRAAx] frameTest p N (b*i) (orbitBlocks p N b g i) ≐ one)
    (e : Γ ⊢[PRAAx] mixedDimension p N b g (b*i) (orbitBlocks p N b g i) ≐ b) :
    Γ ⊢[PRAAx] PackedRectangle.mul p N (b*i) (b*i) (orbitBlocks p N b g i) (orbitAction p N b g i) ≐
      PackedRectangle.mul p N N (b*i) (tupleWord p N g) (orbitBlocks p N b g i) := by
  have hp := hf.andE₁
  have u := le_trans Common.one_le_two hp
  have eq := Common.pos_of_one_le hi
  ipra_rw [eq] at f using [subst_frameTest,subst_orbitBlocks]
  ipra_rw [eq] at e using [subst_mixedDimension,subst_orbitBlocks]
  unfold orbitAction
  ipra_rw [eq,pred_succ] using [subst_mul,subst_orbitBlocks,subst_frameInverse,subst_previousBlocks,
    subst_orbitLift,subst_tupleWord]
  have cover := overlap_full hp hb (tupleWord_frame hf hg) (blockKrylov_lt _ _ u hb) f e
  exact blockKrylov_stable hp hb f (mul_lt _ _ _ _ _ u) cover

#print axioms orbitHead_lt
#print axioms orbitBlocks_head
#print axioms orbitBlocks_stable

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
