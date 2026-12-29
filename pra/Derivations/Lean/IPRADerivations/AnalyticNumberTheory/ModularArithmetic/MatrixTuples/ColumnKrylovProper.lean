import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnInvariantCoset
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKrylovOverlap

/-! # The first dependent block before the ambient dimension

A nonzero overlap either lowers the rank or recovers the entire
initial block. In the latter case the prefix spans a proper
invariant space and a second average gives cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open PackedRectangle (size frameTest subst_frameTest blockKrylov_lt block_width_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b g i z : PTm n} {D W : PTm 2}

theorem orbit_overlap_positive (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le b N) (hk : Γ ⊢[PRAAx] le (b*i) N)
    (fail : Γ ⊢[PRAAx] frameTest p N (b*succ i) (orbitBlocks p N b g (succ i)) ≐ zero) :
    Γ ⊢[PRAAx] le one (mixedDimension p N b g (b*i) (orbitBlocks p N b g i)) := by
  ipra_rw [orbitBlocks_step _ _ _ _ _] at fail using [subst_frameTest]
  exact overlap_positive hf (eq_add_of_le hb) (block_width_succ _ _) hk fail

theorem orbit_proper_zero (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (ih : Γ ⊢[PRAAx] smallerCosets D W p N b z)
    (hi : Γ ⊢[PRAAx] le one i) (proper : Γ ⊢[PRAAx] lt (b*i) N)
    (f : Γ ⊢[PRAAx] frameTest p N (b*i) (orbitBlocks p N b g i) ≐ one)
    (fail : Γ ⊢[PRAAx] frameTest p N (b*succ i) (orbitBlocks p N b g (succ i)) ≐ zero) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have hp := hf.andE₁
  have h := le_of_lt (half_proper hb hl)
  have bound := blockKrylov_lt (tupleWord p N g) i (le_trans Common.one_le_two hp) h
  have pos := Common.one_le_mul b i hb hi
  have fix : Γ ⊢[PRAAx] fixedAlong D W p N b z g (b*i) (orbitBlocks p N b g i) := by
    ipra_rw [Common.pos_of_one_le hi] using [subst_fixedAlong,subst_orbitBlocks]
    exact fixedAlong_blocks (pred i) hf h hg v
  have lo := orbit_overlap_positive hf h (le_of_lt proper) fail
  have up := overlap_le hp (eq_add_of_le h) (tupleWord_frame hf hg) bound f
  ipra_cases (lt_or_eq_of_le up) as [small,full] with [hf,hb,hl,hg,v,ih,hi,proper,f,h,bound,pos,fix,lo]
  · exact mixed_transfer hf hl pos (le_of_lt proper) hg v bound f fix ih lo small
  exact invariant_coset_zero hf pos proper h hg v bound f (orbitBlocks_head g hf.andE₁ h hi)
    (orbitBlocks_stable hf h hg hi f full) fix

#print axioms orbit_overlap_positive
#print axioms orbit_proper_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
