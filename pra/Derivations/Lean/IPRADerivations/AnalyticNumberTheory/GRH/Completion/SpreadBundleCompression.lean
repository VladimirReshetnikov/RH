import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslateBundle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRectangularCompression

/-! Compression of the full matrix follows by checking the individual
translates. The two tables can use different parameters and row counts. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateBundle

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadMatrixTrace (same row read subst_same)
open SpreadOrthogonalProjector (gram)
open SpreadProjectionPairing (orthogonal)
open SpreadTranslatedTable (translate subst_translate)
open SpreadTranslatedArray (paired)
open SpreadMatrixCompression (energy compressed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def image (T S : PTm 3) (R G L M d x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    same (translate T (Syn.shift L) (Syn.shift d) (var 0) (Syn.shift x))
      (rightMap (Syn.shift R) (translate S (Syn.shift M) (Syn.shift d) (var 0) (Syn.shift y))
        (Syn.shift L) (Syn.shift M) (Syn.shift d)) (Syn.shift L) (Syn.shift d))

ipra_subst image [Syn.subst_shift,Syn.shift_subst]

theorem compression_at (T S : PTm 3) (R G L M d x y g i j : PTm n)
    (e : Γ ⊢[PRAAx] image T S R G L M d x y)
    (hg : Γ ⊢[PRAAx] lt g G) (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (bundle T G L d x) i (g*d+j) ≐
      cell (rightMap R (bundle S G M d y) L M (G*d)) i (g*d+j) := by
  have h : Γ ⊢[PRAAx] same (translate T L d g x) (rightMap R (translate S M d g y) L M d) L d := by
    ipra_elim e at g with [hg] using [image,subst_same,subst_translate,subst_rightMap]
  refine (at_column T G L d x g i j hg hi hj).eqTrans ((read h hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
      (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (paired hg hj)).eqSymm)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hg,hj] using [subst_scalarData,subst_bundle,subst_translate]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _)
    (at_column S _ _ _ _ _ _ _ hg ht hj).eqSymm).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem assembled (T S : PTm 3) (R G L M d x y : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (e : Γ ⊢[PRAAx] image T S R G L M d x y) :
    Γ ⊢[PRAAx] same (bundle T G L d x) (rightMap R (bundle S G M d y) L M (G*d)) L (G*d) := by
  unfold same
  ipra_enter [hi] with [hd,e] using [subst_image,subst_bundle,subst_rightMap]
  unfold row
  ipra_enter [hj] with [hi,hd,e] using [subst_image,subst_bundle,subst_rightMap]
  have qr := div_mod_at (x := var 0) (Common.pos_of_one_le hd)
  have hg := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hd)
    (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have eq := qr.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  ipra_rw [eq] using [subst_cell]
  exact compression_at T S _ _ _ _ _ _ _ _ _ _ e hg hi qr.andE₂

def total (T : PTm 3) (G L d y : PTm n) := energy (gram (bundle T G L d y) L (G*d)) (G*d) (G*d)

ipra_subst total [SpreadOrthogonalProjector.subst_gram,SpreadMatrixCompression.subst_energy]

theorem compression (T S : PTm 3) (R G L M d x y : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] orthogonal (gram R L M) M)
    (e : Γ ⊢[PRAAx] image T S R G L M d x y) :
    Γ ⊢[PRAAx] positive (qsub (total S G M d y) (total T G L d x)) :=
  compressed _ _ _ _ _ _ hp (assembled T S R G L M d x y hd e)

#print axioms compression

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateBundle
