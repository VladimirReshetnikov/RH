import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsHornerQuotient

/-!
# The division identity of the rational monic remainder at every point

Notation: a row list `F` of `m` rational rows of length one stands for the monic polynomial
`F(Y) = Y^m + F_0·Y^(m−1) + … + F_(m−1)` over `ℚ`; `F' = monicValues (embedRows F m one) m 0` is
its Gaussian coefficient list (length `m+1`, leading coefficient one). A row list `E` of `L` rows
stands for `E_0·Y^(L−1) + … + E_(L−1)`; `Ev(y)` is the value at `y` of its Gaussian coefficient
list `values (embedRows E L one) L 0`.

The tree evaluates the rational Horner remainder
(`RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder`) and the product remainder
`RationalMonicSplitProduct.productRemainder F G H m` only at the roots of `F`. With the quotient of
`CyclotomicRowsHornerQuotient` this module proves the division identities at every Gaussian point
`y`, which is what coefficient comparison (`GaussianRationalMonicRemainderUniqueness`) needs.

Proved, for arbitrary terms:

* `remainder_decomposition`: `Ev(y) = F'(y)·Q(y) + Rv(y)`, with `R` the rational Horner remainder of
  `E` modulo `F` and `Q = remainderQuotient F E m N` a Gaussian list of length `N+1`;
* `product_evaluation`: the value of the computed rational product rows of `G` and `H` is
  `Gv(y)·Hv(y)`;
* `product_remainder_decomposition`: `Gv(y)·Hv(y) = F'(y)·Q(y) + Sv(y)`, with
  `S = productRemainder F G H m` and `Q = productQuotient F G H m` of length `2·(m−1)+1`.

Hypotheses: `1 ≤ m`, `length F = m` and the row shapes. No root of `F` is assumed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsProductDecomposition

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd evaluate)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianPolynomialMonicCompanion (rowShape values monicValues)
open RationalPolynomialMonicCompanionGaussianEmbedding (rowsEmbedded)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (input remainder width)
open RationalMonicSplitProduct (productRemainder)
open RationalGaussianEmbedding (embed scalarZero)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

local notation "embedRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "RationalProduct" => RationalBivariatePolynomialProductGaussianEmbedding.product
local notation "atZero" => embed scalarZero
open private RationalMonicSplitProduct.embedded_rows_evaluation
    RationalMonicSplitProduct.embedded_evaluation_congr
    RationalMonicSplitProduct.product_shape
    RationalMonicSplitProduct.product_evaluation
  from IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Transport of evaluations along embedded rows -/

theorem embedded_rows_evaluation (P Q m c z y : PTm n)
    (hP : Γ ⊢[PRAAx] rowShape P m c) (hQ : Γ ⊢[PRAAx] rowShape Q m c)
    (hE : Γ ⊢[PRAAx] rowsEmbedded P Q m c) : Γ ⊢[PRAAx]
    evaluate (values (embedRows P m (succ c)) m (embed z)) y ≐ evaluate (values Q m (embed z)) y :=
  RationalMonicSplitProduct.embedded_rows_evaluation P Q m c z y hP hQ hE

theorem embedded_evaluation_congr {P Q m k d e : PTm n} (y : PTm n)
    (hP : Γ ⊢[PRAAx] P ≐ Q) (hm : Γ ⊢[PRAAx] m ≐ k) (hd : Γ ⊢[PRAAx] d ≐ e) :
    Γ ⊢[PRAAx] evaluate (values (embedRows P m (succ d)) m atZero) y ≐
      evaluate (values (embedRows Q k (succ e)) k atZero) y :=
  RationalMonicSplitProduct.embedded_evaluation_congr y hP hm hd

/-! ### The rational remainder -/

/-- The Gaussian quotient of the rational Horner remainder of `E` (with `N+1` rows) modulo `F`. -/
def remainderQuotient (F E m N : PTm n) : PTm n :=
  CyclotomicRowsHornerQuotient.quotient (embedRows F m one) (embedRows E (succ N) one) m zero zero
    atZero (succ N)

ipra_subst remainderQuotient

theorem remainder_quotient_length (F E m N : PTm n) :
    Γ ⊢[PRAAx] length (remainderQuotient F E m N) ≐ succ N :=
  CyclotomicRowsHornerQuotient.quotient_length _ _ _ _ _ _ _

/-- **Division identity of the rational Horner remainder.** At every point `y`,
`Ev(y) = F'(y)·Q(y) + Rv(y)`. -/
theorem remainder_decomposition (F E m N y : PTm n) (h : Γ ⊢[PRAAx] input F E m zero zero N) :
    Γ ⊢[PRAAx] evaluate (values (embedRows E (succ N) one) (succ N) atZero) y ≐
      qadd (qmul (evaluate (monicValues (embedRows F m one) m atZero) y)
          (evaluate (remainderQuotient F E m N) y))
        (evaluate (values (embedRows (remainder F E m zero zero N) m one) m atZero) y) :=
  let F' := embedRows F m one; let E' := embedRows E (succ N) one
  let C := remainder F E m zero zero N
  (CyclotomicRowsHornerQuotient.full_decomposition F' E' m zero zero (succ N) atZero y
    (Prf.andE₁ h) (RationalBivariateGaussianEmbedding.embedded_row_shape F m zero)
    (RationalBivariateGaussianEmbedding.embedded_row_shape E (succ N) zero)).eqTrans
    (qadd_congr (.eqRefl _)
      ((embedded_evaluation_congr y (.eqRefl C) (.eqRefl m)
          (by dsimp [width]; ipra_ring : Γ ⊢[PRAAx] width zero zero (succ N) ≐ zero).eqSymm).eqTrans
        (embedded_rows_evaluation C
          (GaussianPolynomialMonicHornerReduction.stage F' E' m zero zero (succ N)) m
          (width zero zero (succ N)) scalarZero y
          (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_shape _ _ _ _ _ _ h)
          (GaussianPolynomialMonicHornerReduction.stage_shape _ _ _ _ _ _)
          (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_rows_embedded
            _ _ _ _ _ _ h))).eqSymm)

/-! ### The product rows -/

def productCount (m : PTm n) : PTm n := succ (pred m+pred m)
def productRows (G H m : PTm n) : PTm n := RationalProduct G H (pred m) (pred m) zero zero

ipra_subst productCount
ipra_subst productRows

theorem product_remainder_unfold (F G H m : PTm n) :
    productRemainder F G H m = remainder F (productRows G H m) m zero zero (pred m+pred m) := rfl

theorem product_rows_length (G H m : PTm n) :
    Γ ⊢[PRAAx] length (productRows G H m) ≐ productCount m :=
  RationalBivariatePolynomialProductGaussianEmbedding.product_length G H (pred m) (pred m) zero zero

theorem product_shape (G H m : PTm n) :
    Γ ⊢[PRAAx] rowShape (productRows G H m) (productCount m) zero :=
  RationalMonicSplitProduct.product_shape G H m

/-- The product rows evaluate to the product of the values. -/
theorem product_evaluation (G H m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (values (embedRows (productRows G H m) (productCount m) one)
      (productCount m) atZero) y ≐
      qmul (evaluate (values (embedRows G m one) m atZero) y)
        (evaluate (values (embedRows H m one) m atZero) y) :=
  RationalMonicSplitProduct.product_evaluation G H m y hm

/-! ### The product remainder -/

/-- The Gaussian quotient of the product remainder. -/
def productQuotient (F G H m : PTm n) : PTm n :=
  remainderQuotient F (productRows G H m) m (pred m+pred m)

ipra_subst productQuotient

theorem product_quotient_length (F G H m : PTm n) :
    Γ ⊢[PRAAx] length (productQuotient F G H m) ≐ productCount m :=
  remainder_quotient_length _ _ _ _

/-- **Division identity of the product remainder.** At every point `y`,
`Gv(y)·Hv(y) = F'(y)·Q(y) + Sv(y)` with `S = productRemainder F G H m`. -/
theorem product_remainder_decomposition (F G H m y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] length F ≐ m) (Fs : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] qmul (evaluate (values (embedRows G m one) m atZero) y)
        (evaluate (values (embedRows H m one) m atZero) y) ≐
      qadd (qmul (evaluate (monicValues (embedRows F m one) m atZero) y)
          (evaluate (productQuotient F G H m) y))
        (evaluate (values (embedRows (productRemainder F G H m) m one) m atZero) y) :=
  (product_evaluation G H m y hm).eqSymm.eqTrans
    (remainder_decomposition F (productRows G H m) m (pred m+pred m) y
      (.andI hm (.andI hF (.andI Fs (.andI (product_rows_length G H m) (product_shape G H m))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsProductDecomposition
