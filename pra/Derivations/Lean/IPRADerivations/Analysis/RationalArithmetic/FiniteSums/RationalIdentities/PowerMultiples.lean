import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.LinearCombination
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions

/-! # Natural multiples by powers in rational arithmetic -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNaturalFractions

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalRepresentations (represents_multiply)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerMultiple (p c z : PTm n) := natCode (pw p c*z)
ipra_subst powerMultiple [subst_natCode]

theorem power_multiple_zero (p z : PTm n) : Γ ⊢[PRAAx] powerMultiple p zero z ≐ natCode z :=
  natCode_congr ((congrMul (pw_zero p) (.eqRefl _)).eqTrans (one_mul _))

theorem power_multiple_mul (p a b x y : PTm n) :
    Γ ⊢[PRAAx] powerMultiple p (a+b) (x*y) ≐ multiply (powerMultiple p a x) (powerMultiple p b y) := by
  refine (natCode_congr ?_).eqTrans (natCode_multiply _ _).eqSymm
  ipra_rw [pw_add]
  ipra_ring

def unitWeight (y z : PTm n) := multiply y (normalize (ZT.ofNat one) z)
ipra_subst unitWeight [subst_multiply,subst_normalize,ZT.subst_ofNat]

theorem unit_weight_cancel (y z : PTm n) (hz : Γ ⊢[PRAAx] le one z)
    (hy : Γ ⊢[PRAAx] wellFormed y) :
    Γ ⊢[PRAAx] y ≐ multiply (unitWeight y z) (natCode z) :=
  (undivided z y hz hy).eqSymm.eqTrans ((multiply_congr (.eqRefl _) (multiply_commutative _ _)).eqTrans
    (multiply_commutative _ _))

theorem multiply_normalized_nat (a : ZT n) (b z : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] normalize (a * ZT.ofNat z) b ≐ multiply (normalize a b) (natCode z) := by
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hb)
    (RationalArithmetic.multiply_guard _ _) (normalize_preserves_value _ _ hb)
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ hb)
      (normalize_preserves_value _ _ (le_refl one))) hb (Common.one_le_mul _ _ hb (le_refl one)) ?_
  ipra_lc

#print axioms multiply_normalized_nat
#print axioms power_multiple_zero
#print axioms power_multiple_mul
#print axioms unit_weight_cancel

end LeanProofs.IPRA.Analysis.RationalNaturalFractions
