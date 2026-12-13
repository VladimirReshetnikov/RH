import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitProduct

/-! Lift the actual pivot frame to the d-column table. Its rank is the score read by the greedy procedure, and each translated lifted column is cancelled by the existing stack. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalRowElimination (shape rowDot)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMatrixFiniteSums (scalarDot)
open SpreadTranslateTuple (push subst_push)
open SpreadTranslateStack (width subst_width stack subst_stack preimage subst_preimage)
open SpreadGreedyStack (score target domain read_score)
open SpreadPreimageFrame (frame subst_frame frame_shape)
open SpreadSuffixKernel (vectorAt subst_vectorAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (v d m y h g : PTm n)

def basis :=
  let L := stack T (push h g) v m y
  rightMap (inclusion d m) (frame L v (width h m) m) d m (preimage T h g v m y)

def witness (i : PTm n) := vectorAt (stack T (push h g) v m y) v (width h m) m i

ipra_subst basis
ipra_subst witness

theorem score_at (hv : Γ ⊢[PRAAx] target y ≐ v) (hm : Γ ⊢[PRAAx] domain y ≐ m) :
    Γ ⊢[PRAAx] inst2 (score T) g (pairT h y) ≐ preimage T h g v m y := by
  refine (read_score _ _ _ _).eqTrans ?_
  ipra_rw [hv,hm] using [subst_preimage]

theorem shape_rank (hd : Γ ⊢[PRAAx] le m d) :
    let k := preimage T h g v m y
    let B := basis T v d m y h g
    Γ ⊢[PRAAx] shape B d k ⋏ (rank B d k ≐ k) := by
  intro k B
  let L := stack T (push h g) v m y
  exact .andI (right_map_shape _ _ _ _ _)
    (SpreadLiftedFrame.full_product _ _ _ _ _ (shape_inclusion d m) (frame_shape L v (width h m) m)
      (full _ _ hd) (SpreadPreimageFrame.full_rank _ _ _ _))

theorem cancellation (i r : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m d)
    (hr : Γ ⊢[PRAAx] lt r v) (hi : Γ ⊢[PRAAx] lt i (preimage T h g v m y)) :
    Γ ⊢[PRAAx] qadd (rowDot (stack T h v m y) (width h m) (witness T v m y h g i) r)
      (scalarDot (table T v d (pairT g y)) (basis T v d m y h g) d r i) ≐ qzero := by
  let L := stack T (push h g) v m y
  have e := transport T v d m (pairT g y) (frame L v (width h m) m) _ r i hd hr hi
  exact (qadd_congr (.eqRefl _) e.eqSymm).eqTrans
    (SpreadPreimageRelation.cancellation T h g v m y i r hm hr hi)

#print axioms score_at
#print axioms shape_rank
#print axioms cancellation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit
