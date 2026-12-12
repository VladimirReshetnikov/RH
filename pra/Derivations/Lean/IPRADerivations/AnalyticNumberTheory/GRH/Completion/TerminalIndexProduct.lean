import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexConvolution
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicProductRemainder

/-! Compute the product law from determinants before division. An
identity valid only modulo the common modulus may use a polynomial
witness. For a genuine polynomial product the output determinant's
own quotient supplies the witness automatically. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalHorner (evaluate qmul subst_evaluate subst_qmul)
open GaussianRationalMonicProductRemainder (productDecomposition reduced_product_coefficients)
open GaussianRationalMonicReduction (reducedRemainder reducedQuotient reduction_evaluation
  remainder_canonical remainder_length quotient_length)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def represents (F m X A a : PTm n) :=
  scalarRows X m ≐ reducedRemainder (polynomial F m) A m a

theorem paired_of_witness (F m G H X A B C W a b c w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ b)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (hg : Γ ⊢[PRAAx] represents F m G A a)
    (hh : Γ ⊢[PRAAx] represents F m H B b)
    (hx : Γ ⊢[PRAAx] represents F m X C c)
    (e : Γ ⊢[PRAAx] productDecomposition (polynomial F m) A B W
      (reducedRemainder (polynomial F m) C m c)) :
    Γ ⊢[PRAAx] paired F X G H m := by
  apply paired_of_coefficients F X G H m hm
  unfold represents at hg hh hx
  ipra_rw [hg,hh,hx] using [subst_agrees,subst_reducedPair]
  exact reduced_product_coefficients _ _ _ _ _ m a b w hm (monic_length _ _ _) (monic_head _ _ _)
    ha hb hw (remainder_length _ _ _ _) (remainder_canonical _ _ _ _) e

def multiplies (A B C : PTm n) : Fm PTm n := .all
  (qmul (evaluate (Syn.shift A) (var 0)) (evaluate (Syn.shift B) (var 0)) ≐
    evaluate (Syn.shift C) (var 0))

ipra_subst multiplies [Syn.subst_shift,Syn.shift_subst,subst_evaluate,subst_qmul]

theorem paired_of_product (F m G H X A B C a b c : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ b)
    (hc : Γ ⊢[PRAAx] length C ≐ succ c)
    (hg : Γ ⊢[PRAAx] represents F m G A a)
    (hh : Γ ⊢[PRAAx] represents F m H B b)
    (hx : Γ ⊢[PRAAx] represents F m X C c)
    (e : Γ ⊢[PRAAx] multiplies A B C) :
    Γ ⊢[PRAAx] paired F X G H m := by
  refine paired_of_witness F m G H X A B C (reducedQuotient (polynomial F m) C m c)
    a b c (succ c) hm ha hb (quotient_length _ _ _ _) hg hh hx ?_
  unfold productDecomposition
  ipra_enter with [hm,hc] using [subst_length]
  exact e.allOpen.eqTrans (reduction_evaluation _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _) hc)

#print axioms paired_of_witness
#print axioms paired_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
