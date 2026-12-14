import IPRADerivations.Algebra.DividedPowers.Readers
import IPRADerivations.Algebra.FiniteSeries.BinomialProduct

/-! # Derivatives of products, squares and cubes of derivative tables

Each identity reads a single arbitrary row. The proof never divides
by the row number, so the formulas apply at positive characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem derivative_product (f g : PTm 2) (q F R S x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] binomialConvolution f g q F R S x y (succ m) ≐
      coeffAdd q F (binomialConvolution (derivative f) g q F R S x y m)
        (binomialConvolution f (derivative g) q F R S x y m) := by
  refine binomial_leibniz _ _ _ _ _ _ _ _ _ _ _ _ _ hq ?_ ?_
  · ipra_enter [_hi]
    exact (derivative_at _ _ _).eqSymm
  · ipra_enter [_hi]
    exact (derivative_at _ _ _).eqSymm

theorem derivative_square (f : PTm 2) (q F R S x m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] binomialConvolution f f q F R S x x (succ m) ≐
      coeffScale q F two (binomialConvolution (derivative f) f q F R S x x m) :=
  (derivative_product _ _ _ _ _ _ _ _ _ hq).eqTrans (binomial_double _ _ _ _ _ _ _ _ _ hq hF)

theorem derivative_cube (f : PTm 2) (q F R S x m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let sq := binomialProductBody f f
    let data := productData q F R S x x
    Γ ⊢[PRAAx] binomialConvolution sq f q F R S data x (succ m) ≐
      coeffScale q F (succ two) (binomialConvolution sq (derivative f) q F R S data x m) := by
  intro sq data
  have pos := le_trans Common.one_le_two hq
  have twice : Γ ⊢[PRAAx] binomialConvolution (derivative sq) f q F R S data x m ≐
      coeffScale q F two (binomialConvolution (binomialProductBody (derivative f) f) f q F R S data x m) := by
    unfold data sq
    refine binomial_scale _ _ _ _ _ _ _ _ _ _ _ _ pos ?_
    ipra_enter [_hi] with [pos,hF] using [subst_productData]
    refine (derivative_at _ _ _).eqTrans ((binomial_product_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
    exact (derivative_square _ _ _ _ _ _ _ pos hF).eqTrans
      (scalar_right_congr _ _ _ (binomial_product_at _ _ _ _ _ _ _ _ _).eqSymm)
  have assoc := binomial_assoc (derivative f) f f q F R S x x x m hq hF hR
  have swap := assoc.eqTrans (binomial_comm _ _ _ _ _ _ _ _ _ pos hF)
  have fixed := binomial_scale_one sq (derivative f) q F R S data x m pos
  refine (derivative_product _ _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ (twice.eqTrans (scalar_right_congr _ _ _ swap)) fixed.eqSymm).eqTrans ?_
  refine (scalar_add_vec _ _ _ _ _ pos).eqSymm.eqTrans ?_
  ipra_rw [succ_eq_add_one two] using [subst_coeffScale]

#print axioms derivative_product
#print axioms derivative_square
#print axioms derivative_cube

end LeanProofs.IPRA.Algebra.DividedPowers
