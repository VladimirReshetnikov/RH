import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAdjoin

/-! The extended Gram program is block diagonal before reduction. First split the last row of each chart at a fixed place and then sum this identity over the places. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadNeighborPadding (flag_off)
variable (R M : PTm 1) (B C : Basis) (U V W Z : PTm 2)
variable {r a b m f t : PTm n}

theorem extend_sum (i j l y : PTm n) (e : Γ ⊢[PRAAx] inst1 R y ≐ succ r) :
    let m := inst1 M y
    Γ ⊢[PRAAx] inst2 (contract (transpose (join R M U V)) (join R M W Z))
        i (address (succ r) l j y) ≐
      front m j*front m i*inst2 (contract (transpose U) W) i (address r l j y) +
      tail m j*tail m i*inst2 (contract (transpose V) Z) (monus i m)
        (address zero l (monus j m) y) := by
  dsimp only
  ipra_rw [single]
  unfold address
  ipra_rw [contract_at,contract_at,sum_succ',kept_prefix _ _ _ _ _ _ _ _ _ _ e,summand_at,
    transpose_at,added R M U V _ _ _ e,added R M W Z _ _ _ e]
  ipra_ring

theorem extend_block (i j l y : PTm n) (e : Γ ⊢[PRAAx] inst1 R y ≐ succ r) :
    let m := inst1 M y
    Γ ⊢[PRAAx] inst2 (SpreadNeighborTraceTable.block (adjoin R M B C)) i
        (pairT l (pairT (succ r) (pairT j y))) ≐
      front m j*front m i*inst2 (SpreadNeighborTraceTable.block B) i (pairT l (pairT r (pairT j y))) +
      tail m j*tail m i*inst2 (SpreadNeighborTraceTable.block C) (monus i m)
        (pairT l (pairT zero (pairT (monus j m) y))) := by
  dsimp only
  ipra_rw [SpreadNeighborTraceTable.block_at,SpreadNeighborTraceTable.block_at,SpreadNeighborTraceTable.block_at]
  simp only [adjoin]
  ipra_rw [extend_sum R M B.first C.first B.second C.second i j l y e,
    extend_sum R M B.second C.second B.first C.first i j l y e]
  ipra_ring

theorem extend_gram (i j f y : PTm n) (e : Γ ⊢[PRAAx] inst1 R y ≐ succ r) :
    let m := inst1 M y
    Γ ⊢[PRAAx] inst2 (gram (adjoin R M B C)) i (data (succ r) f j y) ≐
      front m j*front m i*inst2 (gram B) i (data r f j y) +
      tail m j*tail m i*inst2 (gram C) (monus i m) (data zero f (monus j m) y) := by
  dsimp only
  unfold gram data
  ipra_rw [contract_at,contract_at,contract_at]
  ipra_sum_lin on f [_hl] with [e] using [subst_front,subst_tail,subst_inst1]
  ipra_rw [summand_at,summand_at,summand_at,extend_block R M B C _ _ _ _ e]
  ipra_ring

#print axioms extend_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
