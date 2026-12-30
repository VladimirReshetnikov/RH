import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianRealMaximum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianAbelLinearMass
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! # A real mean bound from a nonnegative correction

The sum can be regrouped in any way giving terms with nonnegative
real parts. The individual samples need not have this property. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRealMaximum

open_ipra

open GaussianRationalFiniteSum (sum addBody)
open GaussianRationalHorner (qadd)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianRealPart (real_sum real_add realBody)
open RationalNonnegativeFiniteSums (sum_nonnegative le_add_of_nonnegative)
open RationalRepresentationOrder (rationalLE_zero_of_nonneg_num)
open GaussianPositiveRealArithmetic (sign)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realNonnegative (g : PTm 2) (L y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ sign (fstT (inst2 g (var 0) (Syn.shift y))))

ipra_subst realNonnegative [Syn.shift_subst,Syn.subst_shift,GaussianPositiveRealArithmetic.subst_sign,
  subst_inst2]

theorem real_correction (g : PTm 2) (L y : PTm n) (hg : Γ ⊢[PRAAx] realNonnegative g L y) :
    Γ ⊢[PRAAx] RationalConvexSecants.nonnegative (fstT (sum g L y)) := by
  refine rationalLE_congr (.eqRefl _) (real_sum _ _ _).eqSymm (sum_nonnegative (realBody g) L y ?_)
  unfold RationalFiniteCauchySchwarz.nonnegativeRows
  ipra_enter [hi]
  have h := hg.allOpen.wk.impE hi
  simpa only [realBody,inst2,subst_fstT,Syn.shift] using! rationalLE_zero_of_nonneg_num h

theorem mean_one (f g : PTm 2) (N x L y : PTm n)
    (total : Γ ⊢[PRAAx] sum f N x ≐ sum g L y)
    (hg : Γ ⊢[PRAAx] realNonnegative g L y) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint N)) (fstT (sum (GaussianRationalFiniteSum.addBody f qone) N x)) := by
  have ones := (GaussianAbelLinearMass.constant_one_sum (Γ := Γ) N x).eqTrans
    (GaussianNaturalFraction.natural_radius N).eqSymm
  have e := (GaussianRationalFiniteSum.sum_add f qone N x).eqTrans (GaussianRationalSyntheticDivision.qadd_congr total ones)
  exact rationalLE_congr (.eqRefl _) ((congrFst e).eqTrans (real_add _ _)).eqSymm
    (le_add_of_nonnegative (real_correction g L y hg) _)

#print axioms real_correction
#print axioms mean_one

end LeanProofs.IPRA.Analysis.GaussianRealMaximum
