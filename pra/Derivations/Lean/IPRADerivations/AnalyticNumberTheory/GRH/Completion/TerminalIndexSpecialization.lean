import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTwist
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.GaussianPolynomialMonicRemainderSpecialization

/-! Read the product of two field actions in scalar coefficients.
The width-one coefficient rows are multiplied before the monic
division. Specializing that operation gives ordinary scalar
polynomial multiplication followed by the same monic division. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMonicNormMultiplication (productRemainder)
open GaussianPolynomialMonicCompanion (rowShape values monicValues subst_rowShape subst_values)
open GaussianPolynomialMonicRemainderSpecialization (specialize_stage)
open GaussianRationalMonicReduction (reducedRemainder)
open GaussianRationalPolynomialProduct (product)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (row_shape_congr)
open TerminalCrossScalar (same_remainders)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def convolution (A B m : PTm n) := product A B (pred m) (pred m)
ipra_subst convolution [GaussianRationalPolynomialProduct.subst_product]

private theorem reduce_product (P G H m x i : PTm n)
    (hg : Γ ⊢[PRAAx] rowShape G (succ i) zero)
    (hh : Γ ⊢[PRAAx] rowShape H (succ i) zero) :
    Γ ⊢[PRAAx] reducedRemainder P
      (values (GaussianBivariatePolynomialProduct.product G H i i zero zero) (succ (i+i)) x) m (i+i) ≐
      reducedRemainder P (product (values G (succ i) x) (values H (succ i) x) i i) m (i+i) := by
  apply same_remainders
  ipra_enter [hj] with [hg,hh] using [subst_rowShape,subst_values,
    GaussianBivariatePolynomialProduct.subst_product,GaussianRationalPolynomialProduct.subst_product]
  exact GaussianBivariatePolynomialProduct.specialized_lookup _ _ _ _ _ _ _ _ hg hh
    ((succ_monus_succ _ _).eqSymm.eqTrans hj)

theorem specialized (F G H m x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hh : Γ ⊢[PRAAx] rowShape H m zero) :
    Γ ⊢[PRAAx] values (productRemainder F G H m zero zero zero) m x ≐
      reducedRemainder (monicValues F m x)
        (convolution (values G m x) (values H m x) m) m (pred m+pred m) := by
  let p := pred m
  let K := succ (p+p)
  let A := GaussianBivariatePolynomialProduct.product G H p p zero zero
  have hs : Γ ⊢[PRAAx] rowShape A K (zero+zero) :=
    (GaussianBivariatePolynomialProduct.product_stored _ _ _ _ _ _).andE₂.andE₁
  have e := Common.pos_of_one_le hm
  have b := reduce_product (monicValues F m x) G H m x p
    (row_shape_congr (.eqRefl _) e (.eqRefl _) hg) (row_shape_congr (.eqRefl _) e (.eqRefl _) hh)
  unfold p at b
  ipra_rw [e.eqSymm] at b using [GaussianRationalMonicReduction.subst_reducedRemainder,subst_values,
    GaussianBivariatePolynomialProduct.subst_product,GaussianRationalPolynomialProduct.subst_product]
  have a := specialize_stage F A m (zero+zero) zero K x K hm hf hs (le_refl _)
  exact a.eqTrans b

#print axioms specialized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
