import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAverageAllowance
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledUpper
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds

/-! # Absorbing a fraction of an unknown energy into an error allowance

When 8Z ≤ X ≤ 2(P + T) and T = E + Z, cancellation gives
3T ≤ P + 4E. The same scale that controls P therefore controls T
if twice that scale controls E. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply natCode_add
  natCode_nonnegative add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalAlgebra (multiply_congr multiply_associative multiply_add add_congr
  add_commutative add_associative)
open RationalDivision (multiply_one_left add_recode_left)
open RationalNaturalProducts (multiply_interchange multiply_split_nat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D a X P Z E : PTm n}

private theorem split_product {x y z : PTm n} (A : PTm n) (e : Γ ⊢[PRAAx] x ≐ y*z) :
    Γ ⊢[PRAAx] multiply (natCode x) A ≐ multiply (natCode y) (multiply (natCode z) A) :=
  (multiply_congr ((natCode_congr e).eqTrans (natCode_multiply _ _).eqSymm) (.eqRefl A)).eqTrans
    (multiply_associative _ _ _)

theorem absorb_eighth
    (part : Γ ⊢[PRAAx] rationalLE (multiply (natCode (num 8)) Z) X)
    (total : Γ ⊢[PRAAx] rationalLE X (multiply (natCode two) (add P (add E Z)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (num 3)) (add E Z))
      (add P (multiply (natCode (num 4)) E)) := by
  let T := add E Z
  let F := multiply (natCode (num 4)) E
  have piece : Γ ⊢[PRAAx] rationalLE (multiply (natCode (num 4)) Z) (add P T) := by
    apply cancel_scale Common.one_le_two
    exact rationalLE_congr (split_product _ (by ipra_ring)) (.eqRefl _) (transitive part total)
  have split : Γ ⊢[PRAAx] multiply (natCode (num 4)) T ≐
      add T (multiply (natCode (num 3)) T) := by
    refine (multiply_congr (natCode_congr (show Γ ⊢[PRAAx] num 4 ≐ one + num 3 by ipra_ring))
      (.eqRefl T)).eqTrans ((multiply_split_nat _ _ _).eqTrans ?_)
    exact (add_congr (multiply_one_left T) (.eqRefl _)).eqTrans (add_recode_left _ _)
  have rhs : Γ ⊢[PRAAx] add F (add P T) ≐ add T (add P F) :=
    (add_associative _ _ _).eqSymm.eqTrans ((add_commutative _ _).eqTrans
      (add_congr (.eqRefl T) (add_commutative _ _)))
  exact cancel_add (rationalLE_congr ((multiply_add _ _ _).eqSymm.eqTrans split) rhs
    (add_monotone _ _ _ _ (reflexive F) piece))

theorem average_absorption
    (part : Γ ⊢[PRAAx] rationalLE (multiply (natCode (num 8)) Z) X)
    (total : Γ ⊢[PRAAx] rationalLE X (multiply (natCode two) (add P (add E Z))))
    (base : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) P) (natCode a))
    (error : Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*D)) E) (natCode a)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (add E Z)) (natCode a) := by
  have bound := multiply_monotone _ _ _ (natCode_nonnegative D) (absorb_eighth part total)
  have frac : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (multiply (natCode (num 4)) E))
      (natCode (two*a)) := by
    have e : Γ ⊢[PRAAx] multiply (natCode D) (multiply (natCode (num 4)) E) ≐
        multiply (natCode two) (multiply (natCode (two*D)) E) :=
      (split_product E (Γ := Γ) (.eqRefl (D * num 4))).eqSymm.eqTrans
        (split_product E (by ipra_ring))
    exact rationalLE_congr e.eqSymm (natCode_multiply _ _)
      (multiply_monotone _ _ _ (natCode_nonnegative two) error)
  apply cancel_scale (show Γ ⊢[PRAAx] le one (num 3) by ipra_le!)
  refine transitive (rationalLE_congr (multiply_interchange _ _ _) (multiply_add _ _ _) bound) ?_
  refine rationalLE_congr (.eqRefl _) ((natCode_add _ _).eqTrans
    ((natCode_congr ?_).eqTrans (natCode_multiply _ _).eqSymm)) (add_monotone _ _ _ _ base frac)
  ipra_ring

#print axioms absorb_eighth
#print axioms average_absorption

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
