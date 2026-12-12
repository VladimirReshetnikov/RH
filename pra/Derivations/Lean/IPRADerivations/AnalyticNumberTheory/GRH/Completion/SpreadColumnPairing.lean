import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrincipalPairing

/-! Use the principal trace bound with two lists of coefficients.
Both lists are primitive recursive programs on the same finite
index set, evaluated on independent input data. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul subst_qmul qadd)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (subst_scalarData scalar_body_at)
open GaussianRationalFiniteSum (sum sum_canonical)
open SpreadOrthogonalProjector (adjoint_at subst_adjoint)
open SpreadProjectionPairing (pairing)
open SpreadMatrixTrace (diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vector (X : PTm 2) (N x : PTm n) :=
  table (inst2 X (var 0) (var 2)) N one x

def mixedTerm (X Y : PTm 2) : PTm 2 :=
  qmul (point (inst2 X (var 0) (fstT (var 1)))) (inst2 Y (var 0) (sndT (var 1)))

def inner (X Y : PTm 2) (N x y : PTm n) :=
  sum (mixedTerm X Y) N (pairT x y)

ipra_subst vector
ipra_subst inner [GaussianRationalFiniteSum.subst_sum]

theorem vector_at (X : PTm 2) (N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (vector X N x) i zero ≐ inst2 X i x := by
  refine (table_lookup _ _ _ _ _ _ hi (le_refl one)).eqTrans ?_
  ipra_eval [inst3,subst_inst2]

theorem mixed_at (X Y : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (mixedTerm X Y) i (pairT x y) ≐ qmul (point (inst2 X i x)) (inst2 Y i y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (mixedTerm X Y) ≐ _
  simp only [mixedTerm,subst_qmul,subst_point,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine qmul_congr (point_congr ?_) ?_
  · ipra_rw [fst_pair x y]
  · ipra_rw [snd_pair x y]

theorem vector_pair (X Y : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] pairing (vector X N x) (vector Y N y) N one ≐ inner X Y N x y := by
  have h : Γ ⊢[PRAAx] lt zero one := le_refl _
  unfold pairing SpreadMatrixTrace.tr inner
  refine GaussianRationalFiniteSum.sum_singleton _ _ ?_ (sum_canonical _ _ _)
  rw [diagonal_at]
  refine (right_map_cell _ _ _ _ _ _ _ h h).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hi] using [subst_scalarData,subst_vector,subst_adjoint]
  have l := (adjoint_at (vector X (Syn.shift N) (Syn.shift x)) _ one _ zero hi (le_refl _)).eqTrans
    (point_congr (vector_at X _ (Syn.shift x) _ hi))
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr l (vector_at Y _ _ _ hi)).eqTrans (mixed_at X Y _ _ _).eqSymm)

theorem principal_of_lists (X Y : PTm 2) (N x y a b d w c z : PTm n)
    (hx : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (inner X X N x x)))
    (hy : Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (inner Y Y N y y)))
    (fit : Γ ⊢[PRAAx] le (c*(a+b)) (d*w))
    (read : Γ ⊢[PRAAx] qmul (naturalPoint c) (qadd (inner X Y N x y) (inner Y X N y x)) ≐ z) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*w)) z) := by
  have h := qadd_congr (vector_pair (Γ := Γ) X Y N x y) (vector_pair Y X N y x)
  exact principal (vector X N x) (vector Y N y) N one a b d w c z
    (positive_congr (sub_congr (.eqRefl _) (vector_pair X X N x x).eqSymm) hx)
    (positive_congr (sub_congr (.eqRefl _) (vector_pair Y Y N y y).eqSymm) hy)
    fit ((qmul_congr (.eqRefl _) h).eqTrans read)

#print axioms principal_of_lists

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
