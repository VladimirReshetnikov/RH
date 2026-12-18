import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNaturalWeights
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledUpper

/-! # Adding two nonnegative sums with independent denominators

Retain the original weights of each sum, so an estimate on each
integer enumeration can contribute to a single rational bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_congr natCode_order)
open RationalAlgebra (multiply_congr multiply_associative multiply_add add_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add multiply)
open RationalEnergyComparison (rescale_upper)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (sum denominator denominator_positive subst_denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {F G : PTm 2} {N x y A B D E X W : PTm n}

def weightSum (F : PTm 2) (N x : PTm n) := ap2 (sumF (weights F)) N (params F N x)

def pairWeight (F G : PTm 2) (N x y : PTm n) :=
  denominator G N y * weightSum F N x + denominator F N x * weightSum G N y

def pairBound (F G : PTm 2) (N x y A B : PTm n) :=
  le (A * pairWeight F G N x y) (denominator F N x * denominator G N y * B)

ipra_subst weightSum [subst_ap2,subst_params]
ipra_subst pairWeight [subst_denominator,subst_weightSum]
ipra_subst pairBound [subst_pairWeight,subst_denominator]

theorem clear_scale (E : PTm n) (h : Γ ⊢[PRAAx] multiply (natCode D) X ≐ natCode W) :
    Γ ⊢[PRAAx] multiply (natCode (E*D)) X ≐ natCode (E*W) :=
  (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)).eqTrans
    ((multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) h).eqTrans
      (natCode_multiply _ _)))

theorem cleared_pair (f : Γ ⊢[PRAAx] nonnegativeRows F N x)
    (g : Γ ⊢[PRAAx] nonnegativeRows G N y) :
    Γ ⊢[PRAAx] multiply (natCode (denominator F N x * denominator G N y))
      (add (sum F N x) (sum G N y)) ≐ natCode (pairWeight F G N x y) := by
  have a := clear_scale (denominator G N y) (cleared_sum (cleared _ _ _ f))
  have b := clear_scale (denominator F N x) (cleared_sum (cleared _ _ _ g))
  exact (multiply_add _ _ _).eqTrans ((add_congr
    ((multiply_congr (natCode_congr (mul_comm _ _)) (.eqRefl _)).eqTrans a) b).eqTrans
    (natCode_add _ _))

theorem pair_upper (f : Γ ⊢[PRAAx] nonnegativeRows F N x)
    (g : Γ ⊢[PRAAx] nonnegativeRows G N y)
    (h : Γ ⊢[PRAAx] pairBound F G N x y A B) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode A) (add (sum F N x) (sum G N y))) (natCode B) :=
  rescale_upper (Common.one_le_mul _ _ (denominator_positive _ _ _) (denominator_positive _ _ _))
    h (rationalLE_congr (cleared_pair f g).eqSymm (.eqRefl _) (natCode_order _ _ (le_refl _)))

#print axioms cleared_pair
#print axioms pair_upper

end LeanProofs.IPRA.Analysis.RationalClearedSums
