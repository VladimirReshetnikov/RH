import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSignedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMixedGram

/-! Bounding arbitrary integral isometries by finite Gram data.
Write the positive trace form T as H*H. The columns of U are dual
to those of H, so that U*H is the identity. When X*TX = S the mixed
matrix U*(HX) reads X, up to canonical recoding. Uniform diagonal
bounds for U*U and S now bound every integral entry of X. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianPositiveRealArithmetic (positive subst_positive positive_congr)
open GaussianRationalConjugation (point point_embed point_congr)
open GaussianTranslatedNonconstant (recode recode_eq)
open SpreadMatrixTrace (same subst_same pre post flip read chain assoc reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram product_canonical)
open SpreadNeighborCodeBound (small matrix bound code matrix_bound)
open SpreadNeighborIntegral (integral subst_integral integer)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborGramGap (sub_congr turn_congr)
open SpreadNeighborMixedGram (mixed estimate reflected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonal (T N C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    positive (qsub (naturalPoint (Syn.shift C)) (cell (Syn.shift T) (var 0) (var 0))))

def frame (T H U L N C : PTm n) :=
  same T (gram H L N) N N ⋏ identityCells (rightMap (adjoint U L N) H N L N) N ⋏
    diagonal (gram U L N) N C

ipra_subst diagonal [Syn.subst_shift,Syn.shift_subst,subst_positive,subst_qsub,subst_naturalPoint,subst_cell]
ipra_subst frame [subst_same,subst_gram,subst_identityCells,subst_adjoint,subst_rightMap,subst_diagonal]

theorem transported (H X L N : PTm n) :
    Γ ⊢[PRAAx] same (gram (rightMap H X L N N) L N) (pull (gram H L N) X N) N N :=
  chain (post (rightMap H X L N N) N (reverse_product H X L N N))
    (chain (assoc (adjoint X N N) (adjoint H L N) (rightMap H X L N N) N N L N)
      (pre (adjoint X N N) N (flip (assoc (adjoint H L N) H X N L N N))))

variable {T H U L N C X S i j : PTm n}

theorem image (f : Γ ⊢[PRAAx] frame T H U L N C)
    (h : Γ ⊢[PRAAx] same (pull T X N) S N N) :
    Γ ⊢[PRAAx] same (gram (rightMap H X L N N) L N) S N N :=
  chain (transported H X L N) (chain (pre (adjoint X N N) N (post X N (flip f.andE₁))) h)

theorem at_index (d : Γ ⊢[PRAAx] diagonal T N C) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (cell T j j)) := by
  ipra_elim d at j with [hj] using [subst_positive,subst_qsub,subst_naturalPoint,subst_cell]

theorem real {q : PTm n} (h : Γ ⊢[PRAAx] integer q) :
    Γ ⊢[PRAAx] point (recode q) ≐ recode q :=
  (point_congr h).eqTrans ((point_embed _).eqTrans h.eqSymm)

theorem entry (f : Γ ⊢[PRAAx] frame T H U L N C)
    (h : Γ ⊢[PRAAx] same (pull T X N) S N N) (d : Γ ⊢[PRAAx] diagonal S N C)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (u : Γ ⊢[PRAAx] integer (cell X i j)) :
    Γ ⊢[PRAAx] small (cell X i j) C := by
  let V := rightMap H X L N N
  have a : Γ ⊢[PRAAx] mixed U V L N i j ≐ recode (cell X i j) :=
    left_inverse_map_at H (adjoint U L N) X L N N i j f.andE₂.andE₁ hi hj
  have b := (reflected (Γ := Γ) U V L N i j hi hj).eqSymm.eqTrans
    ((point_congr a).eqTrans (real u))
  have v := positive_congr (sub_congr (.eqRefl _) (read (image f h) hj hj).eqSymm) (at_index d hj)
  refine SpreadNeighborSignedBound.entry u fun neg => ?_
  exact positive_congr (sub_congr (.eqRefl _) (qadd_congr (turn_congr neg a) (turn_congr neg b)))
    (estimate neg U V L N i j C hi hj (at_index f.andE₂.andE₂ hi) v)

theorem product (G Y : PTm n) (f : Γ ⊢[PRAAx] frame T H U L N C)
    (h : Γ ⊢[PRAAx] same (pull T (rightMap G Y N N N) N) S N N)
    (d : Γ ⊢[PRAAx] diagonal S N C) (u : Γ ⊢[PRAAx] integral (rightMap G Y N N N) N) :
    Γ ⊢[PRAAx] le (rightMap G Y N N N) (bound N C) := by
  refine matrix_bound _ _ _ _ ?_
  ipra_enter [hi] with [f,h,d,u] using [subst_frame,subst_pull,subst_same,subst_diagonal,
    subst_integral,subst_rightMap,SpreadNeighborCodeBound.subst_row]
  ipra_enter [hj] with [hi,f,h,d,u] using [subst_frame,subst_pull,subst_same,subst_diagonal,
    subst_integral,subst_rightMap,subst_cell,SpreadNeighborCodeBound.subst_scalar]
  have e := SpreadNeighborResidueMatrix.entry u hi hj
  exact le_congr (recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)) (.eqRefl _)
    (code e (entry f h d hi hj e))

#print axioms product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGramFrame
