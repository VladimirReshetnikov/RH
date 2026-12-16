import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalClearedAverage

/-! # Compare three nonnegative rational terms with independent denominators -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply natCode_add natCode_nonnegative)
open RationalArgmin (rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply add multiply_monotone)
open RationalAlgebra (multiply_congr multiply_associative multiply_add add_congr)
open RationalDivision (rationalEq_refl multiply_rationalEq_congr)
open RationalNaturalProducts (multiply_interchange)
open RationalOrthogonalBasis (le_of_natCode_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescale (a : PTm n) {D r d X x : PTm n}
    (fac : Γ ⊢[PRAAx] D ≐ r*d)
    (h : Γ ⊢[PRAAx] rationalEq (multiply (natCode d) X) (natCode x)) :
    Γ ⊢[PRAAx] multiply (natCode D) (multiply (natCode a) X) ≐ natCode (a*(r*x)) := by
  have e := (natCode_congr fac).eqTrans (natCode_multiply r d).eqSymm
  have inner := (multiply_congr e (.eqRefl X)).eqTrans ((multiply_associative _ _ _).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) h).eqTrans (natCode_multiply _ _)))
  exact (multiply_interchange _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) inner).eqTrans (natCode_multiply _ _))

theorem clear_comparison {D F E X Y Z x y z a b c : PTm n}
    (hx : Γ ⊢[PRAAx] rationalEq (multiply (natCode D) X) (natCode x))
    (hy : Γ ⊢[PRAAx] rationalEq (multiply (natCode F) Y) (natCode y))
    (hz : Γ ⊢[PRAAx] rationalEq (multiply (natCode E) Z) (natCode z))
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode a) X)
      (add (multiply (natCode b) Y) (multiply (natCode c) Z))) :
    Γ ⊢[PRAAx] le (a*(F*E*x)) (b*(D*E*y)+c*(D*F*z)) := by
  let M := D*F*E
  have l := rescale a (show Γ ⊢[PRAAx] M ≐ F*E*D by unfold M; ipra_ring) hx
  have r := rescale b (show Γ ⊢[PRAAx] M ≐ D*E*F by unfold M; ipra_ring) hy
  have s := rescale c (.eqRefl M) hz
  apply le_of_natCode_le
  exact rationalLE_congr l ((multiply_add _ _ _).eqTrans
    ((add_congr r s).eqTrans (natCode_add _ _)))
    (multiply_monotone _ _ _ (natCode_nonnegative M) h)

#print axioms clear_comparison

end LeanProofs.IPRA.Analysis.RationalClearedSums
