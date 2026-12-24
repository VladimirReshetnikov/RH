import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # A uniform fractional upper bound on a segment of a rational sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive subst_rationalLE)
open RationalArithmetic (add)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalSumConstants (constantBody sum_constant term_constant)

variable {M : PRAModel} {x : M.V} {f : PTm 2} {a k y D P : PTm 1}

theorem constant_fraction_bound (hd : le one D ∈ theory M x)
    (rows : ∀ i, lt i k ∈ theory M x → rationalLE (inst2 f i y) (fraction P D) ∈ theory M x) :
    rationalLE (sum f k y) (fraction (P*k) D) ∈ theory M x := by
  have bounds : termwiseLE f constantBody k y (fraction P D) ∈ theory M x := by
    unfold termwiseLE
    rw [term_constant]
    refine (bounded_iff M x _ ?_ k).mpr ?_
    · exact le_QF _ _
    simpa only [term,subst_rationalLE,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using rows
  ipra_derive [hd,bounds]
  have value := (sum_constant k (fraction P D) (RationalNormalForm.normalize_well_formed _ _ hd)).eqTrans
    ((fraction_multiply P D k one hd (le_refl one)).eqTrans (fraction_congr (.eqRefl _) (Common.mul_one_right D)))
  exact rationalLE_congr (.eqRefl _) value (sum_monotone f constantBody k y _ bounds)

theorem segment_fraction_bound (hd : le one D ∈ theory M x)
    (rows : ∀ i, lt i k ∈ theory M x → rationalLE (inst2 f (a+i) y) (fraction P D) ∈ theory M x) :
    rationalLE (sum f (a+k) y) (add (sum f a y) (fraction (P*k) D)) ∈ theory M x := by
  have block := constant_fraction_bound (f := offB f) (k := k) (y := pairT a y) (P := P) hd
    (fun i hi => ipra_fact [row := rows i hi] =>
      rationalLE_congr (offset_at f a i y).eqSymm (.eqRefl _) row)
  exact ipra_fact [block] => rationalLE_congr (RationalSumSegments.split f a k y).eqSymm (.eqRefl _)
    (add_monotone _ _ _ _ (reflexive _) block)

#print axioms constant_fraction_bound
#print axioms segment_fraction_bound

end LeanProofs.IPRA.Analysis.RationalFiniteSum
