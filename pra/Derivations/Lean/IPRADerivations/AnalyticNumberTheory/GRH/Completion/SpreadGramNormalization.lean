import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianRealPoints
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramIsometry

/-! Compute the normalized error (b I − C) / t cell by cell.
Conjugation commutes with this normalization at every positive
denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (ofGaussian qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalConjugation (point point_mul point_sub)
open GaussianRationalSyntheticDivision (qmul_congr)
open ComplexLogarithmRemainder (oneCode subst_oneCode)
open GaussianRationalFiberVandermonde (delta)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitFraction (t : PTm n) := ofGaussian oneCode t

def normalized (b t x u : PTm n) :=
  qmul (unitFraction t) (qsub (qmul (naturalPoint b) u) x)

ipra_subst unitFraction [GaussianRationalHorner.subst_ofGaussian]
ipra_subst normalized

theorem normalized_relation (b t x u : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] relation (naturalPoint b) (naturalPoint t) x (normalized b t x u) u := by
  unfold relation normalized unitFraction naturalPoint
  ipra_gauss_eq with [ht]

theorem real_fraction (t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] point (unitFraction t) ≐ unitFraction t :=
  GaussianRealPoints.point_ofGaussian_oneCode ht

theorem real_natural (b : PTm n) : Γ ⊢[PRAAx] point (naturalPoint b) ≐ naturalPoint b :=
  GaussianRealPoints.point_naturalPoint b

export GaussianRealPoints (delta_star)

theorem normalized_star (b t x y i j : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (e : Γ ⊢[PRAAx] point x ≐ y) :
    Γ ⊢[PRAAx] point (normalized b t x (delta j i)) ≐ normalized b t y (delta i j) := by
  refine (point_mul _ _).eqTrans (qmul_congr (real_fraction t ht) ((point_sub _ _).eqTrans ?_))
  have f := (point_mul _ _).eqTrans (qmul_congr (real_natural b) (delta_star (Γ := Γ) i j))
  ipra_rw [f,e] using [subst_qsub]

#print axioms normalized_relation
#print axioms normalized_star

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
