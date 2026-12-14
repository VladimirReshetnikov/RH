import IPRADerivations.Algebra.FiniteSeries.BinomialAssociativity
import IPRADerivations.Algebra.FiniteSeries.BinomialComm

/-! # Associativity and normalization of divided-power products -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem binomial_assoc (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] binomialConvolution (binomialProductBody f g) h q F R S (productData q F R S x y) z m ≐
      binomialConvolution f (binomialProductBody g h) q F R S x (productData q F R S y z) m := by
  have pos := le_trans Common.one_le_two hq
  refine (binomial_comm _ _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (binomial_left_comm h f g _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine binomial_convolution_congr _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · ipra_enter [_hi]
    exact .eqRefl _
  · ipra_enter [_hi] with [pos,hF] using [subst_productData]
    exact (binomial_product_at h g _ _ _ _ _ _ _).eqTrans
      ((binomial_comm h g _ _ _ _ _ _ _ pos hF).eqTrans (binomial_product_at g h _ _ _ _ _ _ _).eqSymm)


theorem binomial_scale_one (f g : PTm 2) (q F R S x y m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let C := binomialConvolution f g q F R S x y m
    Γ ⊢[PRAAx] coeffScale q F one C ≐ C := by
  dsimp only
  unfold binomialConvolution
  refine fold_scale _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_crossData]
  ipra_rw [binomial_cross_at f g,scale_mul _ _ _ _ _ hq,one_mul] using [subst_coeffScale]

theorem binomial_double (f g : PTm 2) (q F R S x y m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffAdd q F (binomialConvolution f g q F R S x y m)
        (binomialConvolution g f q F R S y x m) ≐
      coeffScale q F two (binomialConvolution f g q F R S x y m) := by
  have row := binomial_scale_one f g q F R S x y m hq
  refine (sum_congr _ _ row.eqSymm ((binomial_comm _ _ _ _ _ _ _ _ _ hq hF).eqTrans row.eqSymm)).eqTrans ?_
  refine (scalar_add_vec _ _ _ _ _ hq).eqSymm.eqTrans ?_
  ipra_rw [show Γ ⊢[PRAAx] one + one ≐ two by ipra_ring] using [subst_coeffScale]

#print axioms binomial_assoc
#print axioms binomial_scale_one
#print axioms binomial_double

end LeanProofs.IPRA.Algebra.FiniteSeries
