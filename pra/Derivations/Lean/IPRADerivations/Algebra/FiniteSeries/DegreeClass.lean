import IPRADerivations.Algebra.FiniteSeries.DegreeWeights
import IPRADerivations.Algebra.FiniteSeries.Tables
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! # Project a packed series onto one total-degree residue class

The weight selects all degrees congruent to a modulo m. After
scaling by m, each multiplier is either zero or m. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeClassWeight : PTm 2 :=
  let m := fstT (var 1)
  select (eqb (rem (var 0) m) (rem (sndT (var 1)) m)) zero one

theorem scaled_indicator (x y m : PTm n) :
    Γ ⊢[PRAAx] m * select (eqb x y) zero one ≐ select (eqb x y) zero m := by
  ipra_cases (eq_or_ne x y) as [same,diff]
  · exact (congrMul (.eqRefl _) (select_one _ _ _ (eqb_of_eq same))).eqTrans
      ((Common.mul_one_right _).eqTrans (select_one _ _ _ (eqb_of_eq same)).eqSymm)
  · exact (congrMul (.eqRefl _) (select_zero _ _ _ (eqb_of_ne diff))).eqTrans
      ((mul_zero _).eqTrans (select_zero _ _ _ (eqb_of_ne diff)).eqSymm)

variable [Coefficients]

def degreeClass (q F d L m a A : PTm n) :=
  degreeWeights degreeClassWeight q F d L A (pairT m a)
omit [Coefficients] in
ipra_subst degreeClass [subst_degreeWeights]

theorem degree_class_at (q F d L m a A i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (degreeClass q F d L m a A) i ≐
      coeffScale q F (select (eqb (rem (quo i (wordBlock d L)) m) (rem a m)) zero one) (entry A i) := by
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  ipra_eval [degreeClassWeight,subst_coeffScale,subst_select,subst_eqb,rem]

theorem degree_class_scaled (q F d L m a A i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (jetScale q F (wordLength d L) m (degreeClass q F d L m a A)) i ≐
      coeffScale q F (select (eqb (rem (quo i (wordBlock d L)) m) (rem a m)) zero m) (entry A i) := by
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (degree_class_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [scaled_indicator] using [subst_coeffScale]

theorem degree_class_support (q F d L m a A : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) (degreeClass q F d L m a A) :=
  degree_weights_support _ _ _ _ _ _ _ hA

#print axioms scaled_indicator
#print axioms subst_degreeClass
#print axioms degree_class_at
#print axioms degree_class_scaled
#print axioms degree_class_support

end LeanProofs.IPRA.Algebra.FiniteSeries
