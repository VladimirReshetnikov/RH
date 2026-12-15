import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.LinearCombination

/-! # Multiplication and division by a positive natural on rational codes -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalNaturalFractions

open_ipra
open RationalArithmetic (multiply multiply_guard)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalRepresentations (represents_multiply)
open RationalNormalForm (normalize_well_formed wellFormed)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize normalize_integer)
open RationalGaussianEmbedding (scalarOne)
open RationalSumConstants (multiply_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_fraction (z x d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] normalize (ZT.ofNat (z*x)) d ≐
      multiply (normalize (ZT.ofNat z) one) (normalize (ZT.ofNat x) d) := by
  have h := represents_multiply _ _ _ _ _ _
    (normalize_preserves_value (Γ := Γ) (ZT.ofNat z) one (le_refl _))
    (normalize_preserves_value (ZT.ofNat x) d hd)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hd)
    (multiply_guard _ _) (normalize_preserves_value _ _ hd) h hd (Common.one_le_mul _ _ (le_refl _) hd) ?_
  ipra_lc

def inverseNat (d : PTm n) := normalize (ZT.ofNat one) d
ipra_subst inverseNat [subst_normalize,ZT.subst_ofNat]

theorem inverse_nat (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] multiply (natCode d) (inverseNat d) ≐ scalarOne := by
  refine (scale_fraction d one d hd).eqSymm.eqTrans ?_
  exact (normalize_integer _ (ZT.ofNat one) _ hd (by ipra_lc)).eqTrans
    (normalize_integer _ _ _ (le_refl _) (by ipra_lc)).eqSymm

theorem cancel_scalar_pair (d x y : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] multiply (multiply (natCode d) x) (multiply (inverseNat d) y) ≐ multiply x y :=
  (RationalNaturalProducts.multiply_shuffle _ _ _ _).eqTrans
    ((multiply_congr (inverse_nat d hd) (.eqRefl _)).eqTrans
      ((multiply_commutative _ _).eqTrans (multiply_one_right _ (multiply_guard _ _))))

theorem undivided (d x : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] multiply (natCode d) (multiply (inverseNat d) x) ≐ x :=
  (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (inverse_nat d hd) (.eqRefl _)).eqTrans
      ((multiply_commutative _ _).eqTrans (RationalSumConstants.multiply_one_right _ hx)))

#print axioms scale_fraction
#print axioms inverse_nat
#print axioms cancel_scalar_pair
#print axioms undivided

end LeanProofs.IPRA.Analysis.RationalNaturalFractions
