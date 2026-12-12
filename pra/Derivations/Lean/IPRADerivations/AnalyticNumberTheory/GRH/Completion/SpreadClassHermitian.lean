import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCenteredTrace
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Symmetrize a Gaussian matrix before measuring the residual.
The trace of the symmetrized matrix reads twice the scaled real
part of the original trace. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_add point_mul point_congr subst_point)
open GaussianRationalConjugationFiniteOperations (point_body_at point_sum)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalSyntheticCoefficientValues (qadd_recode_right)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadGramError (real_natural)
open SpreadMatrixTrace (same row tr diagonal_at)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint involution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reflect (c x y : PTm n) := qmul (naturalPoint c) (qadd x (point y))

def both : PTm 3 :=
  let A := sndT (var 2)
  reflect (fstT (var 2)) (cell A (var 0) (var 1)) (cell A (var 1) (var 0))

def hermitian (A d c : PTm n) := table both d d (pairT c A)

ipra_subst reflect
ipra_subst hermitian

private theorem decoded (a b c A i j : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ c) (e : Γ ⊢[PRAAx] b ≐ A) :
    Γ ⊢[PRAAx] reflect a (cell b i j) (cell b j i) ≐ reflect c (cell A i j) (cell A j i) := by
  ipra_rw [h,e] using [subst_reflect,subst_cell]

theorem hermitian_at (A d c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (hermitian A d c) i j ≐ reflect c (cell A i j) (cell A j i) := by
  refine (table_lookup both _ _ _ _ _ hi hj).eqTrans ?_
  simp only [both,subst_reflect,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact decoded _ _ _ _ i j (fst_pair c A) (snd_pair c A)

theorem reflected (c x y : PTm n) :
    Γ ⊢[PRAAx] point (reflect c y x) ≐ reflect c x y := by
  refine (point_mul _ _).eqTrans (qmul_congr (real_natural c) ((point_add _ _).eqTrans ?_))
  refine (qadd_congr (.eqRefl _) (involution x)).eqTrans ((qadd_recode_right _ _).eqTrans ?_)
  ipra_gauss_eq

theorem hermitian_star (A d c : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (hermitian A d c) d d) (hermitian A d c) d d := by
  unfold same
  ipra_enter [hi] using [subst_hermitian,subst_adjoint]
  unfold row
  ipra_enter [hj] with [hi] using [subst_hermitian,subst_adjoint]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (hermitian_at _ _ _ _ _ hj hi)).eqTrans
      ((reflected _ _ _).eqTrans (hermitian_at _ _ _ _ _ hi hj).eqSymm))

theorem hermitian_trace (A d c : PTm n) :
    Γ ⊢[PRAAx] tr (hermitian A d c) d ≐ reflect c (tr A d) (tr A d) := by
  unfold tr reflect
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (qadd_congr (.eqRefl _) (point_sum _ _ _).eqSymm))
  ipra_qsum_congr [hi] using [subst_hermitian,subst_naturalPoint]
  simp only [point_body_at,diagonal_at]
  exact hermitian_at _ _ _ _ _ hi hi

#print axioms hermitian_star
#print axioms hermitian_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
