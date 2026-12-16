import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquaredBounds
import IPRADerivations.Core.InductTactics

/-! # Magnitude of a sum from termwise bounds with natural weights -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalSquaredBounds

open_ipra
open RationalAlgebra (multiply_congr multiply_add)
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalFiniteSum (term subst_term)
open RationalDivision (multiply_zero_right rationalEq_multiply_congr rationalEq_symm rationalEq_of_eq)
open RationalNonnegativeFiniteSums (product_nonnegative)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_congr natCode_order subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def within (x a : PTm n) := rationalLE (multiply x x) (multiply a a)
ipra_subst within

theorem within_congr {x y a b : PTm n} (hx : Γ ⊢[PRAAx] x ≐ y) (ha : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] within x a) : Γ ⊢[PRAAx] within y b :=
  rationalLE_congr (multiply_congr hx hx) (multiply_congr ha ha) h

theorem scale_nonneg {a : PTm n} (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (k : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (multiply a (natCode k)) :=
  product_nonnegative _ _ ha (natCode_order zero k (zero_le _))

theorem weighted_sum (F w : PTm 2) (m x y a : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      within (term F (var 0) (Syn.shift x))
        (multiply (Syn.shift a) (natCode (inst2 w (var 0) (Syn.shift y)))))) :
    Γ ⊢[PRAAx] within (RationalFiniteSum.sum F m x) (multiply a (natCode (ap2 (sumF w) m y))) := by
  ipra_induct_upto m using [subst_within,subst_multiply,subst_natCode,RationalFiniteSum.subst_sum]
  · have h0 : Γ ⊢[PRAAx] RationalFiniteSum.sum F zero x ≐ scalarZero :=
      (RationalFiniteSum.sum_zero _ _).eqTrans
        (RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.natLit 0) one
          (le_refl one) (by ipra_lc)).eqSymm
    have hz := (multiply_congr (.eqRefl a) (natCode_congr (sum_zero (Γ := Γ) w y))).eqTrans
      (multiply_zero_right a)
    exact within_congr h0.eqSymm hz.eqSymm (reflexive _)
  · ipra_step [ih,hi] with [ha] using
      [subst_within,subst_multiply,subst_natCode,RationalFiniteSum.subst_sum,subst_rationalLE,subst_scalarZero]
    have row := rows.allOpen.wk2.impE hi
    refine within_congr (RationalFiniteSum.sum_succ _ _ _).eqSymm ?_
      (plus (scale_nonneg ha _) (scale_nonneg ha _) ih row)
    exact (multiply_add _ _ _).eqSymm.eqTrans (multiply_congr (.eqRefl _)
      ((natCode_add _ _).eqTrans (natCode_congr (sum_succ' _ _ _).eqSymm)))

#print axioms weighted_sum

end LeanProofs.IPRA.Analysis.RationalSquaredBounds
