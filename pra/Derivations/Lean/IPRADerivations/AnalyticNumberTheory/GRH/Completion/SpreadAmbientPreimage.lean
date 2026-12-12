import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRestrictedTranslate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPreimageRelation

/-! The greedy score is the column rank of a concrete frame in the
ambient space. Each translated column cancels an explicit combination
of earlier columns. The translation here acts on the ambient table. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalRowElimination (shape rowDot)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMatrixFiniteSums (scalarDot)
open SpreadTranslateTuple (push subst_push)
open SpreadTranslateStack (width subst_width stack subst_stack preimage subst_preimage)
open SpreadGreedyStack (score fields read_score)
open SpreadRestrictedTranslate (restricted input params subst_input transport)
open SpreadLiftedFrame (lift subst_lift)
open SpreadSuffixKernel (vectorAt subst_vectorAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (a v c z f x h g : PTm n)

def raw := table T v (c*pw (succ z) f) (pairT g (input a v c z f x))

def previous := stack (restricted T) h v (c*pw z f) (input a v c z f x)

def size := preimage (restricted T) h g v (c*pw z f) (input a v c z f x)

def basis := lift c z f (previous T a v c z f x (push h g)) v (width h (c*pw z f))

def witness (i : PTm n) :=
  vectorAt (previous T a v c z f x (push h g)) v (width h (c*pw z f)) (c*pw z f) i

ipra_subst raw
ipra_subst previous
ipra_subst size
ipra_subst basis
ipra_subst witness

theorem score_at :
    Γ ⊢[PRAAx] inst2 (score (restricted T)) g (pairT h (input a v c z f x)) ≐
      size T a v c z f x h g := by
  have e := (fields (Γ := Γ) a (c*pw (succ z) f) v (c*pw z f) (params c z f x)).andE₂.andE₂
  refine (read_score _ _ _ _).eqTrans ?_
  unfold size input
  ipra_rw [e.andE₁,e.andE₂] using [subst_preimage]

theorem shape_rank (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    let k := size T a v c z f x h g
    let B := basis T a v c z f x h g
    Γ ⊢[PRAAx] shape B (c*pw (succ z) f) k ⋏ (rank B (c*pw (succ z) f) k ≐ k) := by
  intro k B
  let A := previous T a v c z f x (push h g)
  let M := width h (c*pw z f)
  exact .andI (SpreadLiftedFrame.lifted_shape c z f A v M)
    (SpreadLiftedFrame.full_rank c z f A v M hc hz)

theorem cancellation (i r : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hr : Γ ⊢[PRAAx] lt r v) (hi : Γ ⊢[PRAAx] lt i (size T a v c z f x h g)) :
    Γ ⊢[PRAAx] qadd
      (rowDot (previous T a v c z f x h) (width h (c*pw z f)) (witness T a v c z f x h g i) r)
      (scalarDot (raw T a v c z f x g) (basis T a v c z f x h g) (c*pw (succ z) f) r i) ≐ qzero := by
  have hs : Γ ⊢[PRAAx] le one (c*pw z f) := by ipra_le! with [hc,pw_one_le hz f]
  let A := previous T a v c z f x (push h g)
  let B := SpreadPreimageFrame.frame A v (width h (c*pw z f)) (c*pw z f)
  have e := transport T a v c z f x g B _ r i hr hi
  exact (qadd_congr (.eqRefl _) e.eqSymm).eqTrans
    (SpreadPreimageRelation.cancellation (restricted T) h g v _ _ i r hs hr hi)

#print axioms score_at
#print axioms shape_rank
#print axioms cancellation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAmbientPreimage
