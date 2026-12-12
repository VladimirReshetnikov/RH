import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselFrameScale

/-! Recover the scaled Gram identity for the frame used by
the level projection. All amplitude entries are computed from
the original frame and the same operator table. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (same subst_same read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (chain pre post assoc flip reverse_product star)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalConjugation (point_mul)
open SpreadGramError (real_natural)
open SpreadRamifiedBudget (accuracy)
open SpreadClassMass (price)
open SpreadRestriction (inclusion)
open SpreadMatrixCompression renaming energy → massSq
open SpreadLevelScale (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columns (D : PTm 2) (H G P M d b y : PTm n) :=
  stretch (rightMap (combination firstRow D G M P y) H M M d) M d (accuracy b)

ipra_subst columns [accuracy]

theorem projected_frame (D : PTm 2) (H G P M d b y X : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal (combination firstRow D G M P y) M)
    (hx : Γ ⊢[PRAAx] same X (columns D H G P M d b y) M d) :
    Γ ⊢[PRAAx] compressed (amplitude D) G P b d (frameData H M d y) M X := by
  have he := capture_amplitude firstRow D H G M d P y hp
  unfold columns at hx
  unfold compressed same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hx,he] using [subst_dilate,subst_same,subst_gram,subst_stretch,
    subst_rightMap,subst_combination,subst_frameData,accuracy]
  exact (gram_entry _ _ _ _ _ _ _ hx hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (read he hi hj)).eqTrans (dilate_at _ _ _ _ _ hi hj).eqSymm)

theorem before_of_frame (r s m U V D T : PTm 2) (G b P z d M X Q F N J u H y t : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hq : Γ ⊢[PRAAx] orthogonal Q N) (hr : Γ ⊢[PRAAx] inclusion r s J N u)
    (budget : Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F N (d*d)))
    (h : Γ ⊢[PRAAx] product_law r m V T Q (weights firstRow G P) F N J G d u t)
    (he : Γ ⊢[PRAAx] errors (amplitude D) U T G d (frameData H M d y) z t)
    (hp : Γ ⊢[PRAAx] orthogonal (combination firstRow D G M P y) M)
    (hx : Γ ⊢[PRAAx] same X (columns D H G P M d b y) M d) :
    Γ ⊢[PRAAx] before U G (coefficient b) P z d M X :=
  before_of_products r s m U V (amplitude D) T _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hd hj hq hr budget h he
    (projected_frame D _ _ _ _ _ _ _ _ hp hx)

#print axioms projected_frame
#print axioms before_of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
