import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicRemainderUniqueness
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction

/-! # Transfer an exact product decomposition to the original reduced operands -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalMonicProductRemainder

open_ipra
open GaussianRationalHorner (evaluate horner_canonical qadd qmul subst_evaluate subst_qadd subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicCompanion (sub_length difference_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalMonicReduction
  (reducedQuotient reducedRemainder reduction_evaluation quotient_length remainder_length remainder_canonical
    subst_reducedQuotient subst_reducedRemainder)
open GaussianRationalPolynomialBuffers (leftPad added added_length added_evaluation pad_length pad_evaluation)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalSyntheticDivision
  (qone qadd_congr qmul_congr qsub_congr canonicalCoefficients subst_qone)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianCoefficientL1 (subCoefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length

private def addAligned (A B a b : PTm n) : PTm n := added (leftPad A b) (leftPad B a) (a+b)
private def subAligned (A B a b : PTm n) : PTm n := subCoefficients (leftPad A b) (leftPad B a) (a+b)

private theorem pad_aligned_length (A a b : PTm n) (h : Γ ⊢[PRAAx] length A ≐ a) :
    Γ ⊢[PRAAx] length (leftPad A b) ≐ a+b :=
  (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_comm _ _))

private theorem add_aligned_value (A B a b z : PTm n)
    (hA : Γ ⊢[PRAAx] length A ≐ a) (hB : Γ ⊢[PRAAx] length B ≐ b) :
    Γ ⊢[PRAAx] evaluate (addAligned A B a b) z ≐ qadd (evaluate A z) (evaluate B z) :=
  (added_evaluation _ _ _ z (pad_aligned_length A a b hA)
    ((pad_aligned_length B b a hB).eqTrans (add_comm _ _))).eqTrans
      (qadd_congr (pad_evaluation _ _ _) (pad_evaluation _ _ _))

private theorem sub_aligned_value (A B a b z : PTm n)
    (hA : Γ ⊢[PRAAx] length A ≐ a) (hB : Γ ⊢[PRAAx] length B ≐ b) :
    Γ ⊢[PRAAx] evaluate (subAligned A B a b) z ≐ qsub (evaluate A z) (evaluate B z) :=
  (difference_evaluation _ _ _ z (pad_aligned_length A a b hA)
    ((pad_aligned_length B b a hB).eqTrans (add_comm _ _))).eqTrans
      (qsub_congr (pad_evaluation _ _ _) (pad_evaluation _ _ _))

/-- An explicit product decomposition on the original, unreduced operands. -/
def productDecomposition (F A B W C : PTm n) : Fm PTm n := .all
  (qmul (evaluate (Syn.shift A) (var 0)) (evaluate (Syn.shift B) (var 0)) ≐
    qadd (qmul (evaluate (Syn.shift F) (var 0)) (evaluate (Syn.shift W) (var 0)))
      (evaluate (Syn.shift C) (var 0)))
ipra_subst productDecomposition [Syn.subst_shift, Syn.shift_subst]

theorem decomposition_at (F A B W C z : PTm n) (h : Γ ⊢[PRAAx] productDecomposition F A B W C) :
    Γ ⊢[PRAAx] qmul (evaluate A z) (evaluate B z) ≐ qadd (qmul (evaluate F z) (evaluate W z)) (evaluate C z) := by
  simpa only [productDecomposition, Fm.subst_eq, subst_qmul, subst_qadd, subst_evaluate,
    Syn.subst_inst_shift, Syn.inst_zero, Syn.subst_var] using h.allE z

private theorem multiply_decompositions (x y f a b g h : PTm n)
    (hx : Γ ⊢[PRAAx] x ≐ qadd (qmul f a) g) (hy : Γ ⊢[PRAAx] y ≐ qadd (qmul f b) h) :
    Γ ⊢[PRAAx] qmul x y ≐ qadd (qmul f (qadd (qmul a y) (qmul g b))) (qmul g h) := by
  have head : Γ ⊢[PRAAx] qmul (qmul f a) y ≐ qmul f (qmul a y) :=
    GaussianReciprocalHorner.qmul_associative _ _ _
  have tail : Γ ⊢[PRAAx] qmul g y ≐ qadd (qmul f (qmul g b)) (qmul g h) :=
    (qmul_congr (.eqRefl _) hy).eqTrans ((qmul_add _ _ _).eqTrans
      (qadd_congr ((GaussianReciprocalHorner.qmul_associative g f b).eqSymm.eqTrans
        ((qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative g f) (.eqRefl _)).eqTrans
          (GaussianReciprocalHorner.qmul_associative f g b))) (.eqRefl _)))
  exact (qmul_congr hx (.eqRefl _)).eqTrans ((GaussianRationalPolynomialBuffers.distribute_right _ _ _).eqTrans
    ((qadd_congr head tail).eqTrans ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqSymm.eqTrans
      (qadd_congr (qmul_add _ _ _).eqSymm (.eqRefl _)))))

private theorem subtract_quotient (f w s g c : PTm n) (hg : Γ ⊢[PRAAx] GaussianRationalHorner.canonical g)
    (h : Γ ⊢[PRAAx] qadd (qmul f s) g ≐ qadd (qmul f w) c) :
    Γ ⊢[PRAAx] g ≐ qadd (qmul f (qsub w s)) c := by
  have reorder : Γ ⊢[PRAAx] qsub (qadd (qmul f w) c) (qmul f s) ≐ qadd (qsub (qmul f w) (qmul f s)) c := by
    unfold qsub
    exact GaussianRationalSumAlgebra.qadd_swap_tail _ _ _
  exact (GaussianRationalSyntheticDivision.qadd_sub_cancel _ _ hg).eqSymm.eqTrans
    ((qsub_congr h (.eqRefl _)).eqTrans (reorder.eqTrans
      (qadd_congr (GaussianRationalRoundedPower.multiplication_difference _ _ _) (.eqRefl _))))

def reducedProduct (F A B m a b : PTm n) : PTm n :=
  product (reducedRemainder F A m a) (reducedRemainder F B m b) (pred m) (pred m)

def reducedProductRemainder (F A B m a b : PTm n) : PTm n :=
  reducedRemainder F (reducedProduct F A B m a b) m (pred m+pred m)

ipra_subst reducedProduct
ipra_subst reducedProductRemainder

private def correction (F A B m a b : PTm n) : PTm n :=
  let P := product (reducedQuotient F A m a) B (succ a) b
  let Q := product (reducedRemainder F A m a) (reducedQuotient F B m b) (pred m) (succ b)
  addAligned P Q (succ (succ a+b)) (succ (pred m+succ b))

private def correctedWitness (F A B W m a b w : PTm n) : PTm n :=
  subAligned W (correction F A B m a b) (succ w) (succ (succ a+b)+succ (pred m+succ b))

private theorem corrected_witness_length (F A B W m a b w : PTm n) :
    Γ ⊢[PRAAx] length (correctedWitness F A B W m a b w) ≐ succ (w+(succ (succ a+b)+succ (pred m+succ b))) :=
  (sub_length _ _ _).eqTrans (by ipra_ring)

private theorem corrected_decomposition_at (F A B W C m a b w z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ succ m) (lead : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hA : Γ ⊢[PRAAx] length A ≐ succ a) (hB : Γ ⊢[PRAAx] length B ≐ succ b)
    (hW : Γ ⊢[PRAAx] length W ≐ succ w) (read : Γ ⊢[PRAAx] productDecomposition F A B W C) :
    Γ ⊢[PRAAx] evaluate (reducedProduct F A B m a b) z ≐
      qadd (qmul (evaluate F z) (evaluate (correctedWitness F A B W m a b w) z)) (evaluate C z) := by
  let Ga := reducedRemainder F A m a
  let Gb := reducedRemainder F B m b
  let Qa := reducedQuotient F A m a
  let Qb := reducedQuotient F B m b
  let P := product Qa B (succ a) b
  let Q := product Ga Qb (pred m) (succ b)
  let p := succ (succ a+b)
  let q := succ (pred m+succ b)
  let f := evaluate F z
  let g := qmul (evaluate Ga z) (evaluate Gb z)
  have hGa := (remainder_length (Γ := Γ) F A m (succ a)).eqTrans (Common.pos_of_one_le hm)
  have hGb := (remainder_length (Γ := Γ) F B m (succ b)).eqTrans (Common.pos_of_one_le hm)
  have zVal : Γ ⊢[PRAAx] evaluate (correction F A B m a b) z ≐
      qadd (qmul (evaluate Qa z) (evaluate B z)) (qmul (evaluate Ga z) (evaluate Qb z)) :=
    (add_aligned_value P Q p q z (product_length _ _ _ _) (product_length _ _ _ _)).eqTrans
      (qadd_congr (product_evaluation _ _ _ _ _ (quotient_length _ _ _ _) hB)
        (product_evaluation _ _ _ _ _ hGa (quotient_length _ _ _ _)))
  have actual := multiply_decompositions (evaluate A z) (evaluate B z) f (evaluate Qa z) (evaluate Qb z)
    (evaluate Ga z) (evaluate Gb z) (reduction_evaluation F A m a z hm hF lead hA) (reduction_evaluation F B m b z hm hF lead hB)
  have same : Γ ⊢[PRAAx] qadd (qmul f (evaluate (correction F A B m a b) z)) g ≐
      qadd (qmul f (evaluate W z)) (evaluate C z) :=
    (qadd_congr (qmul_congr (.eqRefl _) zVal) (.eqRefl _)).eqTrans (actual.eqSymm.eqTrans (decomposition_at _ _ _ _ _ _ read))
  have fit := sub_aligned_value W (correction F A B m a b) (succ w) (p+q) z hW (added_length _ _ _)
  exact (product_evaluation _ _ _ _ _ hGa hGb).eqTrans
    ((subtract_quotient f (evaluate W z) (evaluate (correction F A B m a b) z) g (evaluate C z)
      (GaussianRationalHorner.qmul_canonical _ _) same).eqTrans (qadd_congr (qmul_congr (.eqRefl _) fit.eqSymm) (.eqRefl _)))

/-- Reduce the actual product of the actual reductions. Its original
coefficient rows equal the remainder of an independently proved
decomposition of the unreduced product. -/
theorem reduced_product_coefficients (F A B W C m a b w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] length F ≐ succ m) (lead : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hA : Γ ⊢[PRAAx] length A ≐ succ a) (hB : Γ ⊢[PRAAx] length B ≐ succ b)
    (hW : Γ ⊢[PRAAx] length W ≐ succ w) (hC : Γ ⊢[PRAAx] length C ≐ m)
    (canon : Γ ⊢[PRAAx] canonicalCoefficients C) (read : Γ ⊢[PRAAx] productDecomposition F A B W C) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift (reducedProductRemainder F A B m a b)) (var 0) ≐ entry (Syn.shift C) (var 0)) := by
  let D := pred m+pred m
  let P := reducedProduct F A B m a b
  let Q := reducedQuotient F P m D
  let S := reducedProductRemainder F A B m a b
  let V := correctedWitness F A B W m a b w
  have hP : Γ ⊢[PRAAx] length P ≐ succ D := product_length _ _ _ _
  have same : Γ ⊢[PRAAx] sameDecomposition F Q V S C := by
    unfold sameDecomposition
    ipra_enter with [hm, hF, lead, hA, hB, hW, read]
      using [D, P, Q, S, V, subst_length, subst_entry, subst_qone, subst_reducedQuotient, subst_reducedProduct,
        subst_reducedProductRemainder, subst_productDecomposition, correctedWitness, correction, addAligned, subAligned,
        GaussianRationalPolynomialBuffers.subst_added, GaussianRationalPolynomialBuffers.subst_leftPad,
        GaussianCoefficientL1.subst_subCoefficients, subst_product, subst_reducedRemainder]
    let sh := fun u : PTm n => Syn.shift u
    let z : PTm (n+1) := var 0
    exact (reduction_evaluation (sh F) (reducedProduct (sh F) (sh A) (sh B) (sh m) (sh a) (sh b))
      (sh m) (pred (sh m)+pred (sh m)) z hm hF lead (product_length _ _ _ _)).eqSymm.eqTrans
        (corrected_decomposition_at (sh F) (sh A) (sh B) (sh W) (sh C) (sh m) (sh a) (sh b) (sh w) z hm hF lead hA hB hW read)
  exact remainder_coefficients_unique_lengths F Q V S C m (succ D) (w+(succ (succ a+b)+succ (pred m+succ b)))
    hF lead (quotient_length _ _ _ _) (corrected_witness_length _ _ _ _ _ _ _ _)
    (remainder_length _ _ _ _) hC (remainder_canonical _ _ _ _) canon same

end LeanProofs.IPRA.Analysis.GaussianRationalMonicProductRemainder
