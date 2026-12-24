import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Propagating positivity and ratio bounds along log-convex triples

For x,y positive with y² ≤ xz, multiply ax ≤ by by y and then use
by² ≤ bxz. Cancelling x leaves ay ≤ bz without forming either ratio. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogConvex

open_ipra
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply)
open RationalDivision (positive)
open RationalNaturalProducts (multiply_interchange)
open RationalOrderLaws (positive_mul positive_of_le_pos positive_right_of_mul_pos
  rationalLE_mul_pos_left cancel_positive_rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b x y z : PTm n}

theorem positive_next (hx : Γ ⊢[PRAAx] positive x) (hy : Γ ⊢[PRAAx] positive y)
    (h : Γ ⊢[PRAAx] rationalLE (multiply y y) (multiply x z)) :
    Γ ⊢[PRAAx] positive z :=
  positive_right_of_mul_pos (positive_of_le_pos (positive_mul hy hy) h) hx

theorem ratio_next (hx : Γ ⊢[PRAAx] positive x) (hy : Γ ⊢[PRAAx] positive y)
    (h : Γ ⊢[PRAAx] rationalLE (multiply y y) (multiply x z))
    (hb : Γ ⊢[PRAAx] positive b)
    (ha : Γ ⊢[PRAAx] rationalLE (multiply a x) (multiply b y)) :
    Γ ⊢[PRAAx] rationalLE (multiply a y) (multiply b z) := by
  have flip : Γ ⊢[PRAAx] multiply y (multiply a x) ≐ multiply x (multiply a y) :=
    ipra_chain [multiply_interchange y a x, multiply_congr (.eqRefl a) (multiply_commutative y x),
      multiply_interchange a x y]
  exact cancel_positive_rationalLE hx (transitive
    (rationalLE_congr flip (multiply_interchange y b y) (rationalLE_mul_pos_left hy ha))
    (rationalLE_congr (.eqRefl _) (multiply_interchange b x z) (rationalLE_mul_pos_left hb h)))

#print axioms positive_next
#print axioms ratio_next

end LeanProofs.IPRA.Analysis.RationalLogConvex
