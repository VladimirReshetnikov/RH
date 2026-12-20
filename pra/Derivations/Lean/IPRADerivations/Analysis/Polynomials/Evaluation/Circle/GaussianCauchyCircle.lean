import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialDisk
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianCauchyPolynomialDifference
import IPRADerivations.Core.BinderTactics

/-! # Bounds on circles for Gaussian rational polynomials

A pointwise distance bound on a circle gives a norm bound on the
polynomial formed by subtracting the two coefficient lists. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (subCoefficients)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderCauchyPolynomialDifference (difference_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace PrimeRemainderCauchyScaledCircle

def unitCircle (z : PTm n) : Fm PTm n := qnormSq z ≐ fraction one one
ipra_subst unitCircle

def evaluatedCircle (C t A B : PTm n) : Fm PTm n :=
  .all (unitCircle (var 0) ⟶ bounded (evaluate (Syn.shift C) (qmul (Syn.shift t) (var 0))) (Syn.shift A) (Syn.shift B))
ipra_subst evaluatedCircle [Syn.shift_subst,Syn.subst_shift]

theorem evaluated_at (C t A B z : PTm n) (h : Γ ⊢[PRAAx] evaluatedCircle C t A B)
    (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx] bounded (evaluate C (qmul t z)) A B := by
  ipra_elim h at z with [hz] using [evaluatedCircle]

open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianPolynomialDisk (diskCap subst_diskCap disk_cap_at)
open GaussianRationalReciprocal (bounded_product_one_right)

/-- A cap on the disk of integer radius `R` gives the cap on its boundary circle. -/
theorem disk_circle (C R B : PTm n) (cap : Γ ⊢[PRAAx] diskCap C R one B one) :
    Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint R one) B one := by
  unfold evaluatedCircle; ipra_enter [hz] with [cap] using [subst_diskCap,subst_unitCircle,subst_radiusPoint]
  exact disk_cap_at _ _ _ _ _ _ cap
    (bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
      (bounded_product_one_right (le_refl one) (radius_bounded _ one (le_refl one))
        (GaussianRationalPowerAlgebra.unit_bounded (var 0) hz)))

end PrimeRemainderCauchyScaledCircle

namespace PrimeRemainderLaplaceCauchyDiskCaps

open PrimeRemainderCauchyScaledCircle (unitCircle evaluatedCircle)

def defectCircle (F C t A B : PTm n) : Fm PTm n := .all
  (unitCircle (var 0) ⟶
    distanceBounded (evaluate (Syn.shift F) (qmul (Syn.shift t) (var 0)))
      (evaluate (Syn.shift C) (qmul (Syn.shift t) (var 0))) (Syn.shift A) (Syn.shift B))
ipra_subst defectCircle [Syn.shift_subst,Syn.subst_shift]

export GaussianPolynomialDisk (canonicalCoefficients subst_canonicalCoefficients)

theorem difference_circle (F C d t A B : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ d)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (h : Γ ⊢[PRAAx] defectCircle F C t A B) :
    Γ ⊢[PRAAx] evaluatedCircle (subCoefficients F C (succ d)) t A B := by
  ipra_enter [hin] with [df := hF, dc := hC]
  simpa only [Syn.shift,GaussianCoefficientL1.subst_subCoefficients,PTm.subst_succ] using
    bound_congr (difference_evaluation (Syn.shift F) (Syn.shift C) (Syn.shift d)
        (qmul (Syn.shift t) (var 0)) df dc).eqSymm
      (.eqRefl _) (.eqRefl _) (h.allOpen.wk.impE Prf.hyp0)

end PrimeRemainderLaplaceCauchyDiskCaps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
