import IPRADerivations.Algebra.FiniteSeries.DegreeClassShift
import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Algebra.FiniteSeries.Frobenius

/-! # Shifting a degree-class weight onto a coefficient of a product

A degree weight read at j = i + b in class u = a + b selects the
ordinary coefficient at i in class a. Multiplication normalizes the
selected coefficient, so the input series may have arbitrary codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_class_weight_shift (m i a b j u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] j ≐ i + b) (hu : Γ ⊢[PRAAx] u ≐ a + b) :
    Γ ⊢[PRAAx] inst2 degreeClassWeight j (pairT m u) ≐
      select (eqb (rem i m) (rem a m)) zero one := by
  have read : Γ ⊢[PRAAx] inst2 degreeClassWeight (i+b) (pairT m (a+b)) ≐
      select (eqb (rem (i+b) m) (rem (a+b) m)) zero one := by
    ipra_eval [degreeClassWeight,subst_select,subst_eqb,rem]
  refine (congrInst2 _ hj (Common.congrPairT (.eqRefl _) hu)).eqTrans (read.eqTrans ?_)
  ipra_rw [degree_class_translate m i a b hm] using [subst_select]

variable [Coefficients] [ModularCoefficients]

theorem degree_class_product_shift (q F R S N m i a b j u X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] j ≐ i + b) (hu : Γ ⊢[PRAAx] u ≐ a + b) :
    Γ ⊢[PRAAx] coeffScale q F (inst2 degreeClassWeight j (pairT m u))
      (coeffMul q F R S X (entry A i)) ≐
        coeffMul q F R S X (entry (congruencePart q F N m a A) i) := by
  have weight := degree_class_weight_shift m i a b j u hm hj hu
  ipra_cases (eq_or_ne (rem i m) (rem a m)) as [hit,miss] with [hq,hi,weight]
  · have on := weight.eqTrans (select_one _ _ _ (eqb_of_eq hit))
    refine Prf.eqTrans ?_ (mul_pair_congr q F R S (.eqRefl X) (congruence_part_keep q F N m a A i hi hit).eqSymm)
    ipra_rw [on] using [subst_coeffScale]
    exact one_product _ _ _ _ _ _ hq
  · have off := weight.eqTrans (select_zero _ _ _ (eqb_of_ne miss))
    refine Prf.eqTrans ?_ ((mul_pair_congr _ _ _ _ (.eqRefl _)
      (congruence_part_drop _ _ _ _ _ _ _ hi miss)).eqTrans (empty_product _ _ _ _ _)).eqSymm
    exact ModularCoefficients.coeff_scale_dvd _ _ _ _ hq
      ((congrAp2 remF off (.eqRefl _)).eqTrans (rem_zero _))

omit [ModularCoefficients] in
private theorem swap_scalars (q F c s X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F c (coeffScale q F s X) ≐
      coeffScale q F s (coeffScale q F c X) := by
  refine (scale_mul _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq).eqSymm)
  ipra_rw [mul_comm] using [subst_coeffScale]

/-- Pass a scaled coefficient identity through a translated degree filter. -/
theorem degree_class_product_transfer (q F R S N m i a b j u X A B c s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] j ≐ i + b) (hu : Γ ⊢[PRAAx] u ≐ a + b)
    (row : Γ ⊢[PRAAx] coeffScale q F c B ≐ coeffScale q F s (entry A i)) :
    Γ ⊢[PRAAx] coeffScale q F c (coeffScale q F (inst2 degreeClassWeight j (pairT m u))
      (coeffMul q F R S B X)) ≐
        coeffScale q F s (coeffMul q F R S X (entry (congruencePart q F N m a A) i)) := by
  have product : Γ ⊢[PRAAx] coeffScale q F c (coeffMul q F R S B X) ≐
      coeffScale q F s (coeffMul q F R S X (entry A i)) := by
    refine (coeff_scalar_left _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
    refine (mul_pair_congr _ _ _ _ row (.eqRefl _)).eqTrans ((coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans ?_)
    exact coeff_scalar_right _ _ _ _ _ _ _ hq hF
  refine (swap_scalars _ _ _ _ _ hq).eqTrans ((scalar_right_congr _ _ _ product).eqTrans ?_)
  exact (swap_scalars _ _ _ _ _ hq).eqTrans (scalar_right_congr _ _ _
    (degree_class_product_shift q F R S N m i a b j u X A hq hm hi hj hu))

#print axioms degree_class_weight_shift
#print axioms degree_class_product_shift
#print axioms degree_class_product_transfer

end LeanProofs.IPRA.Algebra.FiniteSeries
