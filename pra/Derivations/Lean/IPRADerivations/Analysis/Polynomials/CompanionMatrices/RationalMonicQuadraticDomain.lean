import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSeparation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalCartesian

/-! The quotient by X² + 1 is a domain. Evaluation at the imaginary
unit separates all reduced rational coefficient lists. This concerns
the actual monic remainder program and allows noncanonical input rows. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMonicDomain

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianArctangentCayleyValues (imaginaryCode imaginaryPoint)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape values_length values_lookup monic_head monic_tail monic_length)
open GaussianRationalCartesian (pair_zero square)
open GaussianRationalFiniteProduct (raw_one_left)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianTranslatedNonconstant (recode_canonical)
open GaussianRationalHorner (evaluate qzero qadd qmul hornerF horner_succ canonical)
open GaussianRationalSyntheticDivision (qone qone_canonical first_prefix qadd_congr qmul_congr qzero_add)
open GaussianReciprocalHorner (qadd_zero_right)
open RationalGaussianEmbedding (embed subst_embed embed_canonical)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicKernel (zeroAt)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalScalarRows (row_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G z : PTm n}

theorem two_terms (C z : PTm n) (b a : PTm n) (len : Γ ⊢[PRAAx] length C ≐ two)
    (e : Γ ⊢[PRAAx] entry C zero ≐ b) (f : Γ ⊢[PRAAx] entry C one ≐ a)
    (hb : Γ ⊢[PRAAx] canonical b) :
    Γ ⊢[PRAAx] evaluate C z ≐ qadd (qmul b z) a := by
  have first := (first_prefix C z).eqTrans ((qadd_congr (.eqRefl _) e).eqTrans (qzero_add _ hb))
  exact (congrAp3 hornerF len (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_succ C z one).eqTrans (qadd_congr (qmul_congr first (.eqRefl _)) f))

theorem reduced_two (G z : PTm n) :
    Γ ⊢[PRAAx] evaluate (scalarRows G two) z ≐
      qadd (qmul (embed (cell G zero zero)) z) (embed (cell G one zero)) :=
  two_terms _ _ _ _ (values_length _ _ _) (row_value G two zero Common.one_le_two)
    (row_value G two one (le_refl two)) (embed_canonical _)

theorem quadratic_separation : Γ ⊢[PRAAx] separating two imaginaryPoint := by
  unfold separating
  ipra_enter [h] using [GaussianRationalCartesian.subst_imaginaryPoint]
  have split := pair_zero ((reduced_two _ _).eqSymm.eqTrans h)
  unfold zeroAt
  ipra_enter [hi] with [split] using [subst_embed,subst_cell]
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ hi) as [a,b] with [split]
  · ipra_rw [le_antisymm (Common.le_of_lt_succ a) (zero_le _)] using [subst_embed,subst_cell]
    exact split.andE₁
  ipra_rw [b] using [subst_embed,subst_cell]
  exact split.andE₂

theorem quadratic_value (z : PTm n)
    (a : Γ ⊢[PRAAx] embed (cell F zero zero) ≐ qzero)
    (b : Γ ⊢[PRAAx] embed (cell F one zero) ≐ qone) :
    Γ ⊢[PRAAx] evaluate (polynomial F two) z ≐ qadd (qmul z z) qone := by
  let C := polynomial F two
  have tail (i : PTm n) (hi : Γ ⊢[PRAAx] lt i two) :
      Γ ⊢[PRAAx] entry C (succ i) ≐ embed (cell F i zero) :=
    (monic_tail _ _ _ _ hi).eqTrans ((values_lookup _ _ _ _ hi).eqSymm.eqTrans (row_value _ _ _ hi))
  have head := (first_prefix (Γ := Γ) C z).eqTrans
    ((qadd_congr (.eqRefl _) (monic_head _ _ _)).eqTrans (qzero_add _ qone_canonical))
  have p := (horner_succ C z one).eqTrans ((qadd_congr
    ((qmul_congr head (.eqRefl _)).eqTrans (raw_one_left _))
    ((tail zero Common.one_le_two).eqTrans a)).eqTrans (qadd_zero_right _ (recode_canonical _)))
  exact (congrAp3 hornerF (monic_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_succ C z two).eqTrans (qadd_congr ((qmul_congr p (.eqRefl _)).eqTrans (qmul_recode_left _ _))
      ((tail one (le_refl _)).eqTrans b)))

theorem quadratic_domain (len : Γ ⊢[PRAAx] length F ≐ two)
    (hf : Γ ⊢[PRAAx] rowShape F two zero)
    (a : Γ ⊢[PRAAx] embed (cell F zero zero) ≐ qzero)
    (b : Γ ⊢[PRAAx] embed (cell F one zero) ≐ qone) :
    Γ ⊢[PRAAx] domain F two :=
  domain_of_separating Common.one_le_two len hf
    ((quadratic_value imaginaryPoint a b).eqTrans square)
    quadratic_separation

#print axioms quadratic_domain

end LeanProofs.IPRA.Analysis.RationalMonicDomain
