import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicSplitNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Rational.RationalBivariatePolynomialProductGaussianEmbedding
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalPolynomialMonicHornerReductionGaussianEmbedding

/-!
# Norm multiplication for the computed monic remainder on a split presentation

Compute the ordinary product of the original coefficient lists, then the
actual monic Horner remainder. Each root value of the returned remainder
is the product of the original root values. The split norm formula lifts
these equalities to the rational determinant norm.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicSplitProduct

open_ipra
open GaussianRationalHorner (qmul qzero evaluate hornerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialMonicCompanion (rowShape values monicValues values_lookup values_length)
open RationalPolynomialMonicCompanionGaussianEmbedding (rowsEmbedded row_embedded_at)
open GaussianMonicSplitNorm (split roots root_at productValues valueProduct)
open RationalMonicScalarNorm (norm)
open RationalGaussianEmbedding (embed scalarZero embed_eq_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

local notation "embedRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "RationalProduct" => RationalBivariatePolynomialProductGaussianEmbedding.product
local notation "RationalRemainder" => RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder
local notation "atZero" => embed scalarZero

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem embedded_rows_evaluation (P Q m c z y : PTm n)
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
    let sh (t : PTm n) := Syn.shift t
    let Δ := lt (var 0) (sh m) :: Γ.map Fm.shift
    simpa only [Δ,sh,C,D,Syn.shift,GaussianPolynomialMonicCompanion.subst_values,
      RationalRowSpanGaussianEmbedding.subst_matrix,ConciseIPRA.PTm.subst_succ,
      RationalGaussianEmbedding.subst_embed] using
      (values_lookup (embedRows (sh P) (sh m) (succ (sh c))) (sh m) (embed (sh z)) (var 0) hi).eqTrans
        ((RationalBivariateGaussianEmbedding.row_evaluation (sh P) (sh m) (sh c) (sh z) (var 0) ps hi).eqSymm.eqTrans
          ((RationalPolynomialBuffersGaussianEmbedding.evaluation_transport (entry (sh P) (var 0)) (entry (sh Q) (var 0))
            (succ (sh c)) (sh z) (GaussianPolynomialMonicCompanion.row_shape_at _ _ _ _ ps hi)
            (GaussianPolynomialMonicCompanion.row_shape_at _ _ _ _ qs hi) (row_embedded_at _ _ _ _ _ es hi)).eqTrans
            (values_lookup (sh Q) (sh m) (embed (sh z)) (var 0) hi).eqSymm))
  exact (congrAp3 hornerF (values_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((GaussianRationalLinearProduct.horner_ext C D y m m entries (le_refl _)).eqTrans
      (congrAp3 hornerF (values_length _ _ _).eqSymm (.eqRefl _) (.eqRefl _)))

private theorem embedded_evaluation_congr {P Q m k d e : PTm n} (y : PTm n)
    (hP : Γ ⊢[PRAAx] P ≐ Q) (hm : Γ ⊢[PRAAx] m ≐ k) (hd : Γ ⊢[PRAAx] d ≐ e) :
    Γ ⊢[PRAAx] evaluate (values (embedRows P m (succ d)) m atZero) y ≐
      evaluate (values (embedRows Q k (succ e)) k atZero) y := by
  ipra_congr (evaluate (values (embedRows (var 0) (var 1) (succ (var 2))) (var 1) atZero) (var 3) : PTm 4)
    with [hP, hm, hd, Prf.eqRefl y]

private def productDegree (m : PTm n) : PTm n := pred m + pred m
private def polynomialProduct (G H m : PTm n) : PTm n := RationalProduct G H (pred m) (pred m) zero zero
def productRemainder (F G H m : PTm n) : PTm n :=
  RationalRemainder F (polynomialProduct G H m) m zero zero (productDegree m)
ipra_subst productDegree
ipra_subst polynomialProduct
ipra_subst productRemainder

private theorem product_shape (G H m : PTm n) : Γ ⊢[PRAAx]
    rowShape (polynomialProduct G H m) (succ (productDegree m)) zero :=
  RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr
    (.eqRefl _) (.eqRefl _) (add_zero zero)
    (RationalBivariatePolynomialProductGaussianEmbedding.product_shape G H (pred m) (pred m) zero zero)

private theorem remainder_input (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] length F ≐ m) (Fs : Γ ⊢[PRAAx] rowShape F m zero) : Γ ⊢[PRAAx]
    RationalPolynomialMonicHornerReductionGaussianEmbedding.input F (polynomialProduct G H m) m zero zero (productDegree m) :=
  .andI hm (.andI hF (.andI Fs (.andI
    (RationalBivariatePolynomialProductGaussianEmbedding.product_length G H (pred m) (pred m) zero zero)
    (product_shape G H m))))

theorem product_remainder_shape (F G H m : PTm n) : Γ ⊢[PRAAx] rowShape (productRemainder F G H m) m zero :=
  RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr (.eqRefl _) (.eqRefl _)
    (by unfold RationalPolynomialMonicHornerReductionGaussianEmbedding.width; ipra_ring)
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_computed_shape
      (Γ := Γ) F (polynomialProduct G H m) m zero zero (productDegree m))

private theorem product_evaluation (G H m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (values (embedRows (polynomialProduct G H m) (succ (productDegree m)) one)
      (succ (productDegree m)) atZero) y ≐
      qmul (evaluate (values (embedRows G m one) m atZero) y) (evaluate (values (embedRows H m one) m atZero) y) := by
  let p := pred m
  let N := succ (productDegree m)
  let G' := embedRows G (succ p) one
  let H' := embedRows H (succ p) one
  let P := GaussianBivariatePolynomialProduct.product G' H' p p zero zero
  have pos := Common.pos_of_one_le hm
  exact (embedded_evaluation_congr y (.eqRefl _) (.eqRefl _) (add_zero zero).eqSymm).eqTrans
    ((embedded_rows_evaluation (polynomialProduct G H m) P N (zero+zero) scalarZero y
      (RationalBivariatePolynomialProductGaussianEmbedding.product_shape _ _ _ _ _ _)
      (GaussianBivariatePolynomialProduct.product_stored G' H' p p zero zero).andE₂.andE₁
      (RationalBivariatePolynomialProductGaussianEmbedding.product_rows_embedded (Γ := Γ) G G' H H' p p zero zero
        (RationalPolynomialMonicCompanionGaussianEmbedding.original_rows_embedded _ _ _)
        (RationalPolynomialMonicCompanionGaussianEmbedding.original_rows_embedded _ _ _))).eqTrans
      ((GaussianBivariatePolynomialProduct.product_evaluation G' H' p p zero zero atZero y
        (RationalBivariateGaussianEmbedding.embedded_row_shape (Γ := Γ) G (succ p) zero)
        (RationalBivariateGaussianEmbedding.embedded_row_shape (Γ := Γ) H (succ p) zero)).eqTrans
        (qmul_congr (embedded_evaluation_congr y (.eqRefl G) pos.eqSymm (.eqRefl zero))
          (embedded_evaluation_congr y (.eqRefl H) pos.eqSymm (.eqRefl zero)))))

theorem product_remainder_evaluation (F G H m y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] length F ≐ m) (Fs : Γ ⊢[PRAAx] rowShape F m zero)
    (hy : Γ ⊢[PRAAx] evaluate (monicValues (embedRows F m one) m atZero) y ≐ qzero) : Γ ⊢[PRAAx]
    evaluate (values (embedRows (productRemainder F G H m) m one) m atZero) y ≐
      qmul (evaluate (values (embedRows G m one) m atZero) y)
        (evaluate (values (embedRows H m one) m atZero) y) := by
  let T := polynomialProduct G H m
  let N := succ (productDegree m)
  let C := productRemainder F G H m
  let F' := embedRows F m one
  let T' := embedRows T N one
  let C' := GaussianPolynomialMonicHornerReduction.stage F' T' m zero zero N
  let w := RationalPolynomialMonicHornerReductionGaussianEmbedding.width zero zero N
  have given := remainder_input F G H m hm hF Fs
  exact (embedded_evaluation_congr y (.eqRefl C) (.eqRefl m)
      (by dsimp [w,RationalPolynomialMonicHornerReductionGaussianEmbedding.width]; ipra_ring : Γ ⊢[PRAAx] w ≐ zero).eqSymm).eqTrans
    ((embedded_rows_evaluation C C' m w scalarZero y
      (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_shape _ _ _ _ _ _ given)
      (GaussianPolynomialMonicHornerReduction.stage_shape _ _ _ _ _ _)
      (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_rows_embedded _ _ _ _ _ _ given)).eqTrans
      ((GaussianPolynomialMonicHornerReduction.prefix_evaluation F' T' m zero zero N atZero y N hm
        (RationalBivariateGaussianEmbedding.embedded_row_shape F m zero)
        (RationalBivariateGaussianEmbedding.embedded_row_shape T N zero) hy (le_refl N)).eqTrans
        ((congrAp3 hornerF (values_length _ _ _).eqSymm (.eqRefl _) (.eqRefl _)).eqTrans (product_evaluation G H m y hm))))

private theorem embedded_norm_product (F G m R : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (Fs : Γ ⊢[PRAAx] rowShape F m zero) (Gs : Γ ⊢[PRAAx] rowShape G m zero)
    (hR : Γ ⊢[PRAAx] split (embedRows F m one) m atZero R) : Γ ⊢[PRAAx]
    embed (norm F G m) ≐ valueProduct (embedRows G m one) m atZero R := by
  have h : Γ ⊢[PRAAx] GaussianPolynomialMonicNorm.input F G m zero zero := .andI hm (.andI Fs Gs)
  exact (RationalGaussianEmbedding.embed_equal _ _ (RationalMonicScalarNorm.norm_matches_polynomial F G m h)).eqTrans
    ((RationalPolynomialDeterminantTransport.evaluation_transport
      (RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrix F G m zero zero)
      (GaussianPolynomialMonicNorm.matrix (embedRows F m one) (embedRows G m one) m zero zero) m
      (GaussianPolynomialMonicNorm.width m zero zero) scalarZero
      (RationalPolynomialMonicNorm.matrix_embedded F G m zero zero h)).eqTrans
      (GaussianMonicSplitNorm.norm_evaluation_product _ _ _ _ _ _ _
        (RationalPolynomialMonicNorm.gaussian_input F G m zero zero h) hR))

theorem norm_multiply_remainder (F G H m R : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] length F ≐ m) (Fs : Γ ⊢[PRAAx] rowShape F m zero)
    (Gs : Γ ⊢[PRAAx] rowShape G m zero) (Hs : Γ ⊢[PRAAx] rowShape H m zero)
    (hR : Γ ⊢[PRAAx] split (embedRows F m one) m atZero R) : Γ ⊢[PRAAx]
    RationalArgmin.rationalEq (norm F (productRemainder F G H m) m)
      (RationalArithmetic.multiply (norm F G m) (norm F H m)) := by
  let C := productRemainder F G H m
  let F' := embedRows F m one
  have rule : Γ ⊢[PRAAx] productValues (embedRows G m one) (embedRows H m one) (embedRows C m one) m atZero R := by
    ipra_enter [hin] with [FL := hF, Rs := hR.andE₂.andE₂] using [Fm.subst_eq,
      Foundations.SequenceComposition.subst_length, F', GaussianMonicSplitNorm.subst_roots,
      RationalRowSpanGaussianEmbedding.subst_matrix, RationalGaussianEmbedding.subst_embed,
      RationalGaussianEmbedding.subst_scalarZero, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    let sh (t : PTm n) := Syn.shift t
    let Δ := lt (var 0) (sh m) :: Γ.map Fm.shift
    simpa only [Δ,sh,C,Syn.shift,subst_productRemainder,
      RationalRowSpanGaussianEmbedding.subst_matrix,RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      product_remainder_evaluation (sh F) (sh G) (sh H) (sh m) (entry (sh R) (var 0)) (Order.shift_one_le hm).wk FL
        (by simpa only [Δ,sh,Fm.shift,Syn.shift,GaussianPolynomialMonicCompanion.subst_rowShape,ConciseIPRA.PTm.subst_zero] using Fs.shift.wk)
        (root_at _ _ _ _ _ Rs Prf.hyp0)
  exact (embed_eq_iff _ _).iffMp ((embedded_norm_product F C m R hm Fs (product_remainder_shape _ _ _ _) hR).eqTrans
    ((GaussianMonicSplitNorm.value_product_multiply _ _ _ _ _ _ rule).eqTrans
      ((qmul_congr (embedded_norm_product F G m R hm Fs Gs hR).eqSymm
        (embedded_norm_product F H m R hm Fs Hs hR).eqSymm).eqTrans
          (RationalGaussianEmbedding.embed_multiply _ _).eqSymm)))

theorem norm_prime_product_of_values (F G m R : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (Fs : Γ ⊢[PRAAx] rowShape F m zero) (Gs : Γ ⊢[PRAAx] rowShape G m zero)
    (hR : Γ ⊢[PRAAx] split (embedRows F m one) m atZero R)
    (h : Γ ⊢[PRAAx] GaussianMonicSplitNorm.valuesNonzero (embedRows G m one) m atZero R) :
    Γ ⊢[PRAAx] RationalMonicScalarNorm.normPrimeBalance F G m :=
  RationalDeterminantPrimeProduct.determinant_prime_product_formula _ _
    (.impI (.impE (GaussianMonicSplitNorm.value_product_nonzero _ _ _ _ h).wk
      (((RationalMonicScalarNorm.norm_embedding F G m).eqSymm.eqTrans
        (embedded_norm_product F G m R hm Fs Gs hR)).wk.eqSymm.eqTrans Prf.hyp0)))

theorem norm_multiply_remainder_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le one (var 3) ⟶ length (var 0) ≐ var 3 ⟶ rowShape (var 0) (var 3) zero ⟶
      rowShape (var 1) (var 3) zero ⟶ rowShape (var 2) (var 3) zero ⟶
      split (embedRows (var 0) (var 3) one) (var 3) atZero (var 4) ⟶
      RationalArgmin.rationalEq (norm (var 0) (productRemainder (var 0) (var 1) (var 2) (var 3)) (var 3))
        (RationalArithmetic.multiply (norm (var 0) (var 1) (var 3)) (norm (var 0) (var 2) (var 3)))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (.impI (.impI
    (norm_multiply_remainder _ _ _ _ _ Prf.hyp1.wk.wk.wk.wk Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk
      Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))))

theorem norm_prime_product_of_values_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le one (var 2) ⟶ rowShape (var 0) (var 2) zero ⟶ rowShape (var 1) (var 2) zero ⟶
      split (embedRows (var 0) (var 2) one) (var 2) atZero (var 3) ⟶
      GaussianMonicSplitNorm.valuesNonzero (embedRows (var 1) (var 2) one) (var 2) atZero (var 3) ⟶
      RationalMonicScalarNorm.normPrimeBalance (var 0) (var 1) (var 2)) :=
  closeUniv 4 (.impI (.impI (.impI (.impI (.impI
    (norm_prime_product_of_values _ _ _ _ Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))))


end LeanProofs.IPRA.Analysis.RationalMonicSplitProduct
