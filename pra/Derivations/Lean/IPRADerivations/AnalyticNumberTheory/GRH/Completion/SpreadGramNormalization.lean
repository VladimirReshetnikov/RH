import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramIsometry

/-! Compute the normalized error (b I − C) / t cell by cell.
Conjugation commutes with this normalization at every positive
denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical canonical_unique
  represents_congr qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents subst_naturalPoint)
open GaussianRationalConjugation (point point_mul point_sub point_zero point_one point_congr
  point_canonical point_represents native_one)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootAlgebra (equal_of_values re_scale im_scale im_one)
open ComplexLogarithmRemainder (oneCode subst_oneCode)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)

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
  canonical_unique _ _ oneCode t (point_canonical _) (ofGaussian_canonical _ _ ht) ht
    (represents_congr (.eqRefl _) native_one (.eqRefl _)
      (point_represents _ _ _ ht (ofGaussian_represents _ _ ht))) (ofGaussian_represents _ _ ht)

theorem real_natural (b : PTm n) : Γ ⊢[PRAAx] point (naturalPoint b) ≐ naturalPoint b := by
  have e := natural_point_represents (Γ := Γ) b
  refine canonical_unique _ _ _ one (point_canonical _) (ofGaussian_canonical _ _ (le_refl _))
    (le_refl _) (represents_congr (.eqRefl _) ?_ (.eqRefl _) (point_represents _ _ _ (le_refl _) e)) e
  apply equal_of_values <;> simp only [re_conjugate,im_conjugate,im_scale,im_one]
  ring

theorem delta_star (i j : PTm n) : Γ ⊢[PRAAx] point (delta j i) ≐ delta i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact (point_congr (delta_equal _ _ Prf.hyp0.eqSymm)).eqTrans
      (point_one.eqTrans (delta_equal _ _ Prf.hyp0).eqSymm)
  · have e := delta_unequal j i (Γ := ((i ≐ j) ⟶ Fm.bot) :: Γ) (.impI (.impE Prf.hyp1 Prf.hyp0.eqSymm))
    exact (point_congr e).eqTrans (point_zero.eqTrans (delta_unequal _ _ Prf.hyp0).eqSymm)

theorem normalized_star (b t x y i j : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (e : Γ ⊢[PRAAx] point x ≐ y) :
    Γ ⊢[PRAAx] point (normalized b t x (delta j i)) ≐ normalized b t y (delta i j) := by
  refine (point_mul _ _).eqTrans (qmul_congr (real_fraction t ht) ((point_sub _ _).eqTrans ?_))
  have f := (point_mul _ _).eqTrans (qmul_congr (real_natural b) (delta_star (Γ := Γ) i j))
  ipra_rw [f,e] using [subst_qsub]

#print axioms normalized_relation
#print axioms normalized_star

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
