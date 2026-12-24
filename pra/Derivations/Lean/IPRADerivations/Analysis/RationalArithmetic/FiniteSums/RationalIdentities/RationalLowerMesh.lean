import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFractionSumBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Bounding the total of natural lower approximations to a rational sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalMetric (comparison_to_cleared)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive)
open RationalArithmetic (multiply subst_multiply)
open RationalNonnegativePowers (nat_mul_fraction_bound)
open RationalSignedInteger (natCode subst_natCode natCode_represents)
open RationalSumConstants (sum_nat_codes)

theorem sum_mesh_le {M : PRAModel} {x : M.V} {G H : PTm 2} {J y z P W D : PTm 1}
    (hd : le one D ∈ theory M x)
    (rows : ∀ i, lt i J ∈ theory M x → rationalLE (fraction (inst2 H i z) one)
      (multiply (fraction P one) (inst2 G i y)) ∈ theory M x)
    (majorant : rationalLE (sum G J y) (fraction W D) ∈ theory M x) :
    le (ap2 (sumF H) J z * D) (P * W) ∈ theory M x := by
  have point : Fm.all (lt (var 0) (Syn.shift J) ⟶
      rationalLE (inst2 (natCode H) (var 0) (Syn.shift z))
        (multiply (Syn.shift (natCode P)) (inst2 G (var 0) (Syn.shift y)))) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ J).mpr ?_
    · exact trivial
    intro i hi
    simp only [subst_rationalLE,subst_multiply,subst_inst2,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift]
    rw [show inst2 (natCode H) i z = natCode (inst2 H i z) by simp only [inst2,subst_natCode]]
    exact rows i hi
  ipra_derive [hd,point,majorant]
  have lower := rationalLE_congr (sum_nat_codes H J z) (.eqRefl _)
    (sum_le_scaled (natCode H) G J z y (natCode P) point)
  have both := transitive lower (nat_mul_fraction_bound P hd majorant)
  exact le_congr (mul_comm _ _) (Common.mul_one_right _)
    (comparison_to_cleared _ _ _ _ _ _ (natCode_represents _) (fraction_represents _ _ hd) both)

#print axioms sum_mesh_le

end LeanProofs.IPRA.Analysis.RationalFiniteSum
