import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslateStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPreimageFrame

/-! The frame consists of genuine preimages of the span of the
previous translates. Splitting a joint kernel vector at the old
width exhibits a cancelling combination for every frame column. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPreimageRelation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalRowElimination (shape subst_shape rowDot dotData dotBody dot_body_at
  subst_dotData null_at)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData subst_scalarData scalarBody
  scalar_body_at)
open SpreadTranslateTuple (push subst_push)
open SpreadTranslateStack (width subst_width stack subst_stack grow previous appended shape_stack
  preimage subst_preimage)
open SpreadPreimageFrame (frame subst_frame)
open SpreadSuffixKernel (vectorAt subst_vectorAt joint)
open SpreadPivotExtension (freeCount subst_freeCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem old_dot (f : PTm 3) (c g v s y u r : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hr : Γ ⊢[PRAAx] lt r v) :
    Γ ⊢[PRAAx] rowDot (stack f c v s y) (width c s) u r ≐
      rowDot (stack f (push c g) v s y) (width c s) u r := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hs,hr] using [subst_dotData,subst_stack,subst_push,subst_width]
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (previous f _ (Syn.shift g) _ _ _ _ _ hs hr hj)
    (.eqRefl _)).eqTrans (dot_body_at _ _ _ _).eqSymm)

theorem new_dot (f : PTm 3) (c g v s y A i r : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hr : Γ ⊢[PRAAx] lt r v)
    (hi : Γ ⊢[PRAAx] lt i (freeCount A v (width c s) s)) :
    let M := width c s
    Γ ⊢[PRAAx] scalarDot (table f v s (pairT g y)) (frame A v M s) s r i ≐
      sum (offB dotBody) s (pairT M
        (dotData (stack f (push c g) v s y) (vectorAt A v M s i) r)) := by
  intro M
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hs,hr,hi] using [M,subst_dotData,subst_stack,subst_push,subst_width,
    subst_table,subst_frame,subst_freeCount,subst_vectorAt,subst_scalarData]
  have hcol := (table_lookup f _ _ (pairT (Syn.shift g) (Syn.shift y)) _ _ hr hj).eqTrans
    (appended f (Syn.shift c) _ _ _ _ _ _ hs hr hj).eqSymm
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr hcol (SpreadPreimageFrame.read _ _ _ _ _ _ hj hi)).eqTrans
    ((GaussianRationalFiniteProduct.offset_at dotBody _ _ _).eqTrans (dot_body_at _ _ _ _)).eqSymm)

theorem cancellation (f : PTm 3) (c g v s y i r : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hr : Γ ⊢[PRAAx] lt r v)
    (hi : Γ ⊢[PRAAx] lt i (preimage f c g v s y)) :
    let A := stack f (push c g) v s y
    let M := width c s
    Γ ⊢[PRAAx] qadd (rowDot (stack f c v s y) M (vectorAt A v M s i) r)
      (scalarDot (table f v s (pairT g y)) (frame A v M s) s r i) ≐ qzero := by
  intro A M
  have sh := shape_stack (Γ := Γ) f (push c g) v s y
  ipra_rw [grow c g s] at sh using [subst_shape]
  have hz := null_at _ _ _ _ _ (joint A v M s i sh hi).andE₂ hr
  exact (qadd_congr (old_dot f c g v s y _ r hs hr)
    (new_dot f c g v s y A i r hs hr hi)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split dotBody M s (dotData A (vectorAt A v M s i) r)).eqSymm.eqTrans hz)

#print axioms cancellation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPreimageRelation
