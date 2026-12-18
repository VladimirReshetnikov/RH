import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalProductRatios

/-! # Rescale a correlation by the density s/N

If N times the density equals s, multiplying a correlation by
N times the square of the density converts the reference mass N
to the desired mass s². Only the order N must be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr natCode_nonnegative)
open RationalArgmin (rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDivision (multiply_rationalEq_congr)
open RationalNaturalProducts (multiply_interchange multiply_shuffle)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N s c X Y L B : PTm n}

theorem density_square (hc : Γ ⊢[PRAAx] rationalEq (natCode s) (multiply (natCode N) c))
    (eq : Γ ⊢[PRAAx] X ≐ multiply (natCode N) (multiply (multiply c c) Y)) :
    Γ ⊢[PRAAx] multiply (natCode N) X ≐ multiply (natCode (s*s)) Y := by
  let a := natCode N
  refine (multiply_congr (.eqRefl _) eq).eqTrans ((multiply_associative _ _ _).eqSymm.eqTrans ?_)
  refine (multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr ?_ (.eqRefl _))
  exact (multiply_shuffle a a c c).eqTrans
    ((multiply_rationalEq_congr hc hc).eqSymm.eqTrans (natCode_multiply _ _))

theorem density_bound (hn : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] rationalEq (natCode s) (multiply (natCode N) c))
    (eq : Γ ⊢[PRAAx] X ≐ multiply (natCode N) (multiply (multiply c c) Y))
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode L) Y) (natCode (N*B))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) X) (natCode (B*s*s)) := by
  apply cancel_scale hn
  have left := (multiply_interchange (Γ := Γ) (natCode N) (natCode L) X).eqTrans
    ((multiply_congr (.eqRefl _) (density_square hc eq)).eqTrans (multiply_interchange _ _ _))
  have right : Γ ⊢[PRAAx] multiply (natCode (s*s)) (natCode (N*B)) ≐
      multiply (natCode N) (natCode (B*s*s)) :=
    (natCode_multiply _ _).eqTrans ((natCode_congr (by ipra_ring)).eqTrans (natCode_multiply _ _).eqSymm)
  exact rationalLE_congr left.eqSymm right (multiply_monotone _ _ _ (natCode_nonnegative _) h)

#print axioms density_square
#print axioms density_bound

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
