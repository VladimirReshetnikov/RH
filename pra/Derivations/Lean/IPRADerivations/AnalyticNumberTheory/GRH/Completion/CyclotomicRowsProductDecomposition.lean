import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsHornerQuotient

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
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsProductDecomposition

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd evaluate hornerF)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianPolynomialMonicCompanion (rowShape values monicValues values_lookup values_length)
open RationalPolynomialMonicCompanionGaussianEmbedding (rowsEmbedded row_embedded_at)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (input remainder width)
open RationalMonicSplitProduct (productRemainder)
open RationalGaussianEmbedding (embed scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

local notation "embedRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "RationalProduct" => RationalBivariatePolynomialProductGaussianEmbedding.product
local notation "atZero" => embed scalarZero

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Transport of evaluations along embedded rows -/

theorem embedded_rows_evaluation (P Q m c z y : PTm n)
    (hP : Γ ⊢[PRAAx] rowShape P m c) (hQ : Γ ⊢[PRAAx] rowShape Q m c)
    (hE : Γ ⊢[PRAAx] rowsEmbedded P Q m c) : Γ ⊢[PRAAx]
    evaluate (values (embedRows P m (succ c)) m (embed z)) y ≐ evaluate (values Q m (embed z)) y := by
  let C := values (embedRows P m (succ c)) m (embed z)
  let D := values Q m (embed z)
  have entries : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift C) (var 0) ≐ entry (Syn.shift D) (var 0)) := by
    ipra_enter [hi] with [ps := hP, qs := hQ,
      es := hE] using [GaussianPolynomialMonicCompanion.subst_rowShape,
      RationalPolynomialMonicCompanionGaussianEmbedding.subst_rowsEmbedded]
    let P' := Syn.shift P
    let Q' := Syn.shift Q
    let m' := Syn.shift m
    let c' := Syn.shift c
    let z' := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i m' :: Γ.map Fm.shift
    have first := RationalBivariateGaussianEmbedding.row_evaluation P' m' c' z' i ps hi
    have second := RationalPolynomialBuffersGaussianEmbedding.evaluation_transport (entry P' i) (entry Q' i)
      (succ c') z' (GaussianPolynomialMonicCompanion.row_shape_at _ _ _ _ ps hi)
      (GaussianPolynomialMonicCompanion.row_shape_at _ _ _ _ qs hi) (row_embedded_at _ _ _ _ _ es hi)
    have e := (values_lookup (embedRows P' m' (succ c')) m' (embed z') i hi).eqTrans
      (first.eqSymm.eqTrans (second.eqTrans (values_lookup Q' m' (embed z') i hi).eqSymm))
    simpa only [Δ,P',Q',m',c',z',i,C,D,Syn.shift,GaussianPolynomialMonicCompanion.subst_values,
      RationalRowSpanGaussianEmbedding.subst_matrix,ConciseIPRA.PTm.subst_succ,
      RationalGaussianEmbedding.subst_embed] using e
  exact (congrAp3 hornerF (values_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((GaussianRationalLinearProduct.horner_ext C D y m m entries (le_refl _)).eqTrans
      (congrAp3 hornerF (values_length _ _ _).eqSymm (.eqRefl _) (.eqRefl _)))

theorem embedded_evaluation_congr {P Q m k d e : PTm n} (y : PTm n)
    (hP : Γ ⊢[PRAAx] P ≐ Q) (hm : Γ ⊢[PRAAx] m ≐ k) (hd : Γ ⊢[PRAAx] d ≐ e) :
    Γ ⊢[PRAAx] evaluate (values (embedRows P m (succ d)) m atZero) y ≐
      evaluate (values (embedRows Q k (succ e)) k atZero) y := by
  ipra_congr (evaluate (values (embedRows (var 0) (var 1) (succ (var 2))) (var 1) atZero) (var 3) : PTm 4)
    with [hP, hm, hd, Prf.eqRefl y]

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
        (evaluate (values (embedRows (remainder F E m zero zero N) m one) m atZero) y) := by
  let F' := embedRows F m one
  let E' := embedRows E (succ N) one
  let C := remainder F E m zero zero N
  let C' := GaussianPolynomialMonicHornerReduction.stage F' E' m zero zero (succ N)
  let w := width zero zero (succ N)
  have hm := Prf.andE₁ h
  have widthZero : Γ ⊢[PRAAx] w ≐ zero := by
    dsimp [w, width]; ipra_ring
  have transport := embedded_rows_evaluation C C' m w scalarZero y
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_shape _ _ _ _ _ _ h)
    (GaussianPolynomialMonicHornerReduction.stage_shape _ _ _ _ _ _)
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_rows_embedded _ _ _ _ _ _ h)
  have dec := CyclotomicRowsHornerQuotient.full_decomposition F' E' m zero zero (succ N) atZero y hm
    (RationalBivariateGaussianEmbedding.embedded_row_shape F m zero)
    (RationalBivariateGaussianEmbedding.embedded_row_shape E (succ N) zero)
  exact dec.eqTrans (qadd_congr (.eqRefl _)
    ((embedded_evaluation_congr y (.eqRefl C) (.eqRefl m) widthZero.eqSymm).eqTrans transport).eqSymm)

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
  RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr
    (.eqRefl _) (.eqRefl _) (add_zero zero)
    (RationalBivariatePolynomialProductGaussianEmbedding.product_shape G H (pred m) (pred m) zero zero)

/-- The product rows evaluate to the product of the values. -/
theorem product_evaluation (G H m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (values (embedRows (productRows G H m) (productCount m) one)
      (productCount m) atZero) y ≐
      qmul (evaluate (values (embedRows G m one) m atZero) y)
        (evaluate (values (embedRows H m one) m atZero) y) := by
  let p := pred m
  let N := productCount m
  let G' := embedRows G (succ p) one
  let H' := embedRows H (succ p) one
  let P := GaussianBivariatePolynomialProduct.product G' H' p p zero zero
  have pos := Common.pos_of_one_le hm
  have hG := RationalBivariateGaussianEmbedding.embedded_row_shape (Γ := Γ) G (succ p) zero
  have hH := RationalBivariateGaussianEmbedding.embedded_row_shape (Γ := Γ) H (succ p) zero
  have hp := RationalBivariatePolynomialProductGaussianEmbedding.product_rows_embedded (Γ := Γ) G G' H H'
    p p zero zero
    (RationalPolynomialMonicCompanionGaussianEmbedding.original_rows_embedded _ _ _)
    (RationalPolynomialMonicCompanionGaussianEmbedding.original_rows_embedded _ _ _)
  have trans := embedded_rows_evaluation (productRows G H m) P N (zero+zero) scalarZero y
    (RationalBivariatePolynomialProductGaussianEmbedding.product_shape _ _ _ _ _ _)
    (GaussianBivariatePolynomialProduct.product_stored G' H' p p zero zero).andE₂.andE₁ hp
  exact (embedded_evaluation_congr y (.eqRefl _) (.eqRefl _) (add_zero zero).eqSymm).eqTrans
    (trans.eqTrans ((GaussianBivariatePolynomialProduct.product_evaluation G' H' p p zero zero atZero y
      hG hH).eqTrans
      (qmul_congr (embedded_evaluation_congr y (.eqRefl G) pos.eqSymm (.eqRefl zero))
        (embedded_evaluation_congr y (.eqRefl H) pos.eqSymm (.eqRefl zero)))))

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
        (evaluate (values (embedRows (productRemainder F G H m) m one) m atZero) y) := by
  have given : Γ ⊢[PRAAx] input F (productRows G H m) m zero zero (pred m+pred m) :=
    .andI hm (.andI hF (.andI Fs (.andI (product_rows_length G H m) (product_shape G H m))))
  exact (product_evaluation G H m y hm).eqSymm.eqTrans
    (remainder_decomposition F (productRows G H m) m (pred m+pred m) y given)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsProductDecomposition
