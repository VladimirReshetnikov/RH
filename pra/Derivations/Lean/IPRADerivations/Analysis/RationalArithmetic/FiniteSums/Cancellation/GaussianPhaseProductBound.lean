import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianLineBound

/-! At a common denominator D, let T be D times the product of
the two amplitudes. The averaged cost is at most (J-1)T when
the zeros coincide and zero otherwise. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale
  (naturalPoint natural_point_add natural_point_mul natural_point_zero subst_naturalPoint
   natScale natScale_as_product)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positive_natural positive_zero)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalMonicReconstruction (spike_hit spike_miss)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_price (J A D v : PTm n) (h : Γ ⊢[PRAAx] price A D v) :
    Γ ⊢[PRAAx] price (J*A) D (natScale J v) := by
  unfold price at *
  refine positive_congr ?_ (positive_multiply _ _ (positive_natural J) h)
  refine Prf.eqTrans ?_ (qsub_congr (natural_point_mul _ _)
    (qmul_congr (.eqRefl _) (natScale_as_product _ _).eqSymm))
  ipra_gauss_eq

theorem cleared_product (J a b V W D T : PTm n)
    (h : Γ ⊢[PRAAx] qmul (naturalPoint D) (qmul W V) ≐ naturalPoint T) :
    Γ ⊢[PRAAx] qmul (naturalPoint D) (qmul (phase J a V b) W) ≐
      phase J a (naturalPoint T) b := by
  have f := (qmul_commutative (Γ := Γ) (phase J a V b) W).eqTrans (mul_phase _ _ _ _ _)
  refine (qmul_congr (.eqRefl _) f).eqTrans ((mul_phase _ _ _ _ _).eqTrans ?_)
  ipra_congr (phase (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [Prf.eqRefl J,Prf.eqRefl a,h,Prf.eqRefl b]

theorem same_zero (J a b T : PTm n) (hj : Γ ⊢[PRAAx] le one J) (he : Γ ⊢[PRAAx] b ≐ a) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (pred J*T)) (phase J a (naturalPoint T) b)) := by
  have step := (congrMul (Common.pos_of_one_le hj) (.eqRefl T)).eqTrans (succ_mul _ _)
  have ht : Γ ⊢[PRAAx] naturalPoint (J*T) ≐ naturalPoint (pred J*T+T) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [step]
  have e := (natScale_as_product (Γ := Γ) J (naturalPoint T)).eqTrans
    ((natural_point_mul _ _).eqTrans (ht.eqTrans (natural_point_add _ _).eqSymm))
  have hit := (spike_hit _ _ _ he).eqTrans e
  refine positive_congr (Prf.eqTrans ?_
    (qsub_congr (.eqRefl _) (qsub_congr hit.eqSymm (.eqRefl _)))) positive_zero
  ipra_gauss_eq

theorem distinct_zeros (J a b T : PTm n) (he : Γ ⊢[PRAAx] neg (b ≐ a)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint zero) (phase J a (naturalPoint T) b)) := by
  refine positive_congr (Prf.eqTrans ?_ (qsub_congr natural_point_zero.eqSymm
    (qsub_congr (spike_miss _ _ _ he).eqSymm (.eqRefl _)))) (positive_natural T)
  ipra_gauss_eq

theorem product_price (J a b V W D T A : PTm n) (hj : Γ ⊢[PRAAx] le one J)
    (h : Γ ⊢[PRAAx] qmul (naturalPoint D) (qmul W V) ≐ naturalPoint T)
    (cap : Γ ⊢[PRAAx] (b ≐ a) ⟶ le (pred J*T) A) :
    Γ ⊢[PRAAx] price (J*A) D (natScale J (qmul (phase J a V b) W)) := by
  apply scale_price
  have e := cleared_product J a b V W D T h
  ipra_cases (eq_or_ne b a) as [hit,miss] with [e,hj,cap]
  · refine increase ?_ (cap.impE hit)
    exact positive_congr (qsub_congr (.eqRefl _) e.eqSymm) (same_zero _ _ _ _ hj hit)
  · refine increase ?_ (zero_le A)
    exact positive_congr (qsub_congr (.eqRefl _) e.eqSymm) (distinct_zeros _ _ _ _ miss)

#print axioms product_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
