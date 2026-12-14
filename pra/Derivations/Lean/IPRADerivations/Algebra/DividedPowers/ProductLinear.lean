import IPRADerivations.Algebra.DividedPowers.Readers

/-! # Multiplication of linear combinations of derivative tables

Use an arbitrary reader for the second argument. For the first
argument, all operations on the coefficients take place before
the binomial weights are applied. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_scale (f g : PTm 2) (q F R S a x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] binomialConvolution (scaleReader f) g q F R S (linearData q F a x) y m ≐
      coeffScale q F a (binomialConvolution f g q F R S x y m) := by
  refine binomial_scale _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] using [subst_linearData]
  exact scale_reader_at _ _ _ _ _ _

theorem product_action (f g : PTm 2) (q F R S a x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] binomialConvolution (multiplyReader f) g q F R S (productData q F R S a x) y m ≐
      coeffMul q F R S a (binomialConvolution f g q F R S x y m) := by
  refine binomial_action _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [_hi] using [subst_productData]
  exact multiply_reader_at _ _ _ _ _ _ _ _

theorem product_add (f g h : PTm 2) (q F R S x y w m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] binomialConvolution (addReader f g) h q F R S (linearData q F x y) w m ≐
      coeffAdd q F (binomialConvolution f h q F R S x w m) (binomialConvolution g h q F R S y w m) := by
  refine binomial_add _ _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] using [subst_linearData]
  exact add_reader_at _ _ _ _ _ _ _

#print axioms product_scale
#print axioms product_action
#print axioms product_add

end LeanProofs.IPRA.Algebra.DividedPowers
