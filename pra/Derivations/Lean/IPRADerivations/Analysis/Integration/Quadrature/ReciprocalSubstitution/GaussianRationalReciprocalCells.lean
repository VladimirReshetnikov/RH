import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale

/-! Exact lengths and relative weights on the reciprocal image of a
finite rational quadrature cell. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalCells

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianRationalHorner (positive_product)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply negative add_guard)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalRepresentations (represents_add represents_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imageWidth (V a b : PTm n) : PTm n := fraction (V*monus b a) (a*b)
ipra_subst imageWidth [GaussianEuclideanDistanceName.subst_fraction]

theorem reciprocal_reverse (V a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] rationalLE (fraction V b) (fraction V a) :=
  fraction_order _ _ _ _ (le_trans ha hab) ha
    (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left V hab))

/-- The exact reciprocal width is the original integer width divided
by the product of the two node indices, with a factor V. -/
theorem image_width_read (V a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] add (fraction V a) (negative (fraction V b)) ≐ imageWidth V a b := by
  let D := a*b
  let C := V*monus b a
  have hb := le_trans ha hab
  have hD := positive_product _ _ ha hb
  have lo := represents_negative _ _ _ (fraction_represents V b hb)
  have actual := represents_add _ _ _ _ _ _ (fraction_represents V a ha) lo
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (add_guard _ _)
    (normalize_well_formed _ _ hD) actual (fraction_represents C D hD) hD hD
  have width := natEq (eq_add_of_le hab)
  apply ZT.derive
  simp only [C, D, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul] at width ⊢
  linear_combination (Groth.ι (Q.mk Γ V)*Groth.ι (Q.mk Γ a)*Groth.ι (Q.mk Γ b))*width

/-- Divide the reciprocal cell width by its lower endpoint. This equals
the original cell width divided by its lower endpoint. -/
theorem image_lower_relative_width (V a b : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] multiply (imageWidth V a b) (fraction b V) ≐ fraction (monus b a) a := by
  have hb := le_trans ha hab
  have hD := positive_product a b ha hb
  have hScale := positive_product b V hb hV
  exact (fraction_multiply _ _ _ _ hD hV).eqTrans
    ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans (fraction_rescale _ _ _ ha hScale))

/-- Divide the reciprocal cell width by its upper endpoint. This equals
the original cell width divided by its upper endpoint. -/
theorem image_upper_relative_width (V a b : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] multiply (imageWidth V a b) (fraction a V) ≐ fraction (monus b a) b := by
  have hb := le_trans ha hab
  have hD := positive_product a b ha hb
  have hScale := positive_product a V ha hV
  exact (fraction_multiply _ _ _ _ hD hV).eqTrans
    ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans (fraction_rescale _ _ _ hb hScale))

/-- The reciprocal mesh remains fine uniformly above any supplied
positive start index. -/
theorem unit_cell_width_le (V a A : PTm n) (hA : Γ ⊢[PRAAx] le one A) (later : Γ ⊢[PRAAx] le A a) :
    Γ ⊢[PRAAx] rationalLE (imageWidth V a (succ a)) (fraction V (A*A)) := by
  have ha := le_trans hA later
  have hs := Common.one_le_succ (Γ := Γ) a
  have exactWidth : Γ ⊢[PRAAx] imageWidth V a (succ a) ≐ fraction V (a*succ a) := by
    have width : Γ ⊢[PRAAx] monus (succ a) a ≐ one :=
      (congrMonus (succ_eq_add_one a) (.eqRefl a)).eqTrans (add_monus' one a)
    exact fraction_congr ((congrMul (.eqRefl _) width).eqTrans (Common.mul_one_right V)) (.eqRefl _)
  have gap := le_mul_mono later (le_trans later (le_succ_self a))
  exact RationalArgmin.rationalLE_congr exactWidth.eqSymm (.eqRefl _)
    (fraction_order _ _ _ _ (positive_product _ _ ha hs) (positive_product _ _ hA hA)
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left V gap)))

#print axioms image_width_read
#print axioms image_lower_relative_width
#print axioms image_upper_relative_width
#print axioms unit_cell_width_le

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalCells
