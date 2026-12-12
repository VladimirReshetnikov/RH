import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelLoss

/-! Compute the normalized difference between two Hermitian
tables. The principal term in the single-level estimate can now
be supplied directly as a matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_mul point_sub)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open SpreadMatrixTrace (same row read subst_same)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (t x y : PTm n) := qmul (unitFraction t) (qsub x y)

ipra_subst quotient

private theorem recover (t x y : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] relation qone (naturalPoint t) y (quotient t x y) x := by
  unfold relation quotient naturalPoint unitFraction
  ipra_gauss_eq with [ht]

private theorem conjugate {t x y u v : PTm n} (ht : Γ ⊢[PRAAx] le one t)
    (hx : Γ ⊢[PRAAx] point x ≐ u) (hy : Γ ⊢[PRAAx] point y ≐ v) :
    Γ ⊢[PRAAx] point (quotient t x y) ≐ quotient t u v :=
  (point_mul _ _).eqTrans (qmul_congr (real_fraction t ht) ((point_sub _ _).eqTrans (sub_congr hx hy)))

def centeredEntry : PTm 3 :=
  let z := var 2
  quotient (fstT z) (cell (fstT (sndT z)) (var 0) (var 1))
    (cell (sndT (sndT z)) (var 0) (var 1))

def centered (A B d t : PTm n) := table centeredEntry d d (pairT t (pairT A B))

ipra_subst centered

theorem centered_at (A B d t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (centered A B d t) i j ≐ quotient t (cell A i j) (cell B i j) := by
  refine (table_lookup centeredEntry _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,centeredEntry,subst_quotient,subst_cell]

theorem centered_star (A B d t : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] same (adjoint A d d) A d d) (hb : Γ ⊢[PRAAx] same (adjoint B d d) B d d) :
    Γ ⊢[PRAAx] same (adjoint (centered A B d t) d d) (centered A B d t) d d := by
  unfold same
  ipra_enter [hi] with [ht,ha,hb] using [subst_same,subst_adjoint,subst_centered]
  unfold row
  ipra_enter [hj] with [hi,ht,ha,hb] using [subst_same,subst_adjoint,subst_centered]
  have ea := (adjoint_at _ _ _ _ _ hj hi).eqSymm.eqTrans (read ha hi hj)
  have eb := (adjoint_at _ _ _ _ _ hj hi).eqSymm.eqTrans (read hb hi hj)
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (centered_at _ _ _ _ _ _ hj hi)).eqTrans
      ((conjugate ht ea eb).eqTrans (centered_at _ _ _ _ _ _ hi hj).eqSymm))

theorem centered_relation (A B d t i : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] relation qone (naturalPoint t) (cell B i i) (cell (centered A B d t) i i)
      (cell A i i) :=
  (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _)
    (qmul_congr (.eqRefl _) (centered_at _ _ _ _ _ _ hi hi))).eqTrans (recover _ _ _ ht)

#print axioms centered_star
#print axioms centered_relation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
