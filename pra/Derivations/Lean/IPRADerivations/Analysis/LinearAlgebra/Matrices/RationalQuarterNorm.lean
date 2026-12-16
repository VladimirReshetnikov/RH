import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquaredBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # A common bound on two Hilbert–Schmidt norms

Cauchy–Schwarz gives the same estimate on both cross terms as on the
two squared norms. We cancel only the numerical factor four, so the
common multiplier D may vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_add natCode_multiply)
open RationalArithmetic (add multiply)
open RationalAlgebra (multiply_associative multiply_congr multiply_add add_congr)
open RationalNaturalProducts (multiply_shuffle)
open RationalSquaredBounds (le_of_squares)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalPositiveDefiniteInverse (rationalLE_add_nonneg rationalLE_mul_nonneg sq_nonneg)
open RationalNonnegativeFiniteSums (product_nonnegative)
open private cancel_positive_rationalLE positive_natCode_of_pos natCode_nonneg_rat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H M N s A B D R : PTm n}

theorem hsInner_of_common_bound
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H A M N)) (natCode R))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H B M N)) (natCode R)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsInner G H A B M N)) (natCode R) := by
  have na := hsNormSq_nonneg G H A M N gs gp hs hp
  have nb := hsNormSq_nonneg G H B M N gs gp hs hp
  have nd := natCode_nonneg_rat (Γ := Γ) D
  have cs := hs_cauchy_schwarz G H A B M N gs gp hs hp
  apply le_of_squares (natCode_nonneg_rat R)
  refine transitive ?_ (rationalLE_mul_nonneg (product_nonnegative _ _ nd na)
    (product_nonnegative _ _ nd nb) ha hb)
  exact rationalLE_congr (multiply_shuffle _ _ _ _).eqSymm (multiply_shuffle _ _ _ _).eqSymm
    (rationalLE_mul_nonneg (sq_nonneg _) (sq_nonneg _) (reflexive _) cs)

private theorem add_bounds {a b c : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE (multiply c a) (natCode R))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply c b) (natCode R)) :
    Γ ⊢[PRAAx] rationalLE (multiply c (add a b)) (natCode (R+R)) :=
  rationalLE_congr (multiply_add _ _ _).eqSymm (natCode_add R R) (rationalLE_add_nonneg ha hb)

theorem sum_of_quarter_bounds
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (ha : Γ ⊢[PRAAx] rationalLE (multiply (natCode (num 4*D)) (hsNormSq H H A s s)) (natCode R))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply (natCode (num 4*D)) (hsNormSq H H B s s)) (natCode R)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq H H (matAdd A B s s) s s)) (natCode R) := by
  have ab := hsInner_of_common_bound hs hp hs hp ha hb
  have ba := hsInner_of_common_bound hs hp hs hp hb ha
  have total := add_bounds (add_bounds ha ab) (add_bounds ba hb)
  have expand := (hsInner_add_left (Γ := Γ) H H A B (matAdd A B s s) s s).eqTrans
    (add_congr (hsInner_add_right _ _ _ _ _ _ _) (hsInner_add_right _ _ _ _ _ _ _))
  apply cancel_positive_rationalLE (positive_natCode_of_pos (num 4) (by ipra_le!))
  exact rationalLE_congr
    ((multiply_congr (natCode_multiply _ _).eqSymm expand.eqSymm).eqTrans (multiply_associative _ _ _))
    ((natCode_congr (by ipra_ring)).eqTrans (natCode_multiply _ _).eqSymm) total

#print axioms hsInner_of_common_bound
#print axioms sum_of_quarter_bounds

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
