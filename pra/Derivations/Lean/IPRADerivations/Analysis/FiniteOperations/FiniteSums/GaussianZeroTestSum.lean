import IPRADerivations.Foundations.FirstNonzeroSum
import IPRADerivations.Analysis.Gamma.EulerProducts.Factorials.GaussianGammaFactorialValues
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic

/-! Sum a finite Gaussian observation of a zero test without a
division in the object theory. The signal is the exact count
times C. The additive error grows by at most one unit of 2⁻ᵗ
for each candidate examined. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.Analysis.GaussianZeroTestSum

open_ipra
open LeanProofs.IPRA.Foundations.FirstNonzeroSum (test_nonzero mark)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (eqK rank rank_zero rank_succ)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero natural_point_add subst_naturalPoint)
open GaussianGammaFactorialValues (natural_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def hitsBefore (F : PTm 2) (K x : PTm n) := rank (eqK F zero) K x
ipra_subst hitsBefore [rank]

theorem extend_count (F : PTm 2) (C k x : PTm n) :
    Γ ⊢[PRAAx] C*hitsBefore F k x + C*mark (inst2 F k x) ≐ C*hitsBefore F (succ k) x := by
  have h := rank_succ (Γ := Γ) (eqK F zero) k x
  rw [test_nonzero] at h
  refine Prf.eqTrans ?_ (congrMul (.eqRefl C) h.eqSymm)
  unfold hitsBefore mark
  ipra_ring

theorem average (G F : PTm 2) (K x y C t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      distanceBounded (inst2 G (var 0) (Syn.shift x))
        (naturalPoint (Syn.shift C * mark (inst2 F (var 0) (Syn.shift y)))) one (unit (Syn.shift t)))) :
    Γ ⊢[PRAAx] distanceBounded (sum G K x) (naturalPoint (C*hitsBefore F K y)) K (unit t) := by
  ipra_induct_upto K (le_QF _ _) using [subst_distanceBounded,subst_sum,subst_naturalPoint,
    subst_hitsBefore,subst_unit]
  · have z := (congrMul (.eqRefl C) (rank_zero (Γ := Γ) (eqK F zero) y)).eqTrans (mul_zero _)
    exact distance_congr (GaussianRationalFiniteSum.sum_zero G x).eqSymm
      ((natural_congr z).eqTrans natural_point_zero).eqSymm (.eqRefl _) (.eqRefl _)
      (MetricTactics.distance_refl (unit_positive t))
  · ipra_step [ih,hk] using [subst_distanceBounded,subst_sum,subst_naturalPoint,subst_hitsBefore,subst_unit]
    have u := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ (unit_positive _) ih (h.allOpen.wk2.impE hk)
    exact distance_congr (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
      ((natural_point_add _ _).eqTrans (natural_congr (extend_count F _ _ _))) (by ipra_ring) (.eqRefl _) u

#print axioms extend_count
#print axioms average

end LeanProofs.IPRA.Analysis.GaussianZeroTestSum
