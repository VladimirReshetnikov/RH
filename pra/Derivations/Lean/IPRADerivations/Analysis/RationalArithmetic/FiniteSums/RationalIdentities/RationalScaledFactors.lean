import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Combining two rational ratios given by cross-multiplied equalities -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.Analysis.RationalNaturalProducts

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArithmetic (multiply multiply_guard)
open RationalDivision (reciprocal multiply_one_left multiply_reciprocal_left)
open RationalNormalForm (normalize_fixed_point)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E A B x y u v : PTm n}

theorem combine_scaled (nz : Γ ⊢[PRAAx] nonzero (natCode (A*B)))
    (hx : Γ ⊢[PRAAx] multiply (natCode D) x ≐ multiply (natCode A) u)
    (hy : Γ ⊢[PRAAx] multiply (natCode E) y ≐ multiply (natCode B) v) :
    let c := multiply (natCode (D*E)) (reciprocal (natCode (A*B)))
    Γ ⊢[PRAAx] multiply c (multiply x y) ≐ multiply u v := by
  have num : Γ ⊢[PRAAx] multiply (natCode (D*E)) (multiply x y) ≐
      multiply (natCode (A*B)) (multiply u v) :=
    (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)).eqTrans
      ((multiply_shuffle _ _ _ _).eqTrans ((multiply_congr hx hy).eqTrans
        ((multiply_shuffle _ _ _ _).eqTrans (multiply_congr (natCode_multiply _ _) (.eqRefl _)))))
  refine (multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans
    ((multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) num).eqTrans ?_))
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_reciprocal_left _ nz) (.eqRefl _)).eqTrans
      ((multiply_one_left _).eqTrans (normalize_fixed_point _ (multiply_guard _ _))))

#print axioms combine_scaled

end LeanProofs.IPRA.Analysis.RationalNaturalProducts
