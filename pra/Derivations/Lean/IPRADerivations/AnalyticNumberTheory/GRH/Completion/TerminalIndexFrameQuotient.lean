import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTraceResidue

/-! Allow a quotient identity before reducing the target determinant.
The polynomial quotient for the target is added to the supplied
witness, with independent degree bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 155000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalMonicProductRemainder (productDecomposition)
open GaussianRationalMonicReduction (reducedQuotient)
open GaussianRationalPolynomialBuffers (added_length)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicResidues (rewrite_product)
open TerminalIndexSplit (paired paired_of_witness represents)
open private addAligned from IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicProductRemainder

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paired_modulo (F m X Y Z A B C W a b c w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ b)
    (hc : Γ ⊢[PRAAx] length C ≐ succ c) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (hx : Γ ⊢[PRAAx] represents F m X A a) (hy : Γ ⊢[PRAAx] represents F m Y B b)
    (hz : Γ ⊢[PRAAx] represents F m Z C c)
    (h : Γ ⊢[PRAAx] productDecomposition (polynomial F m) A B W C) :
    Γ ⊢[PRAAx] paired F Z X Y m := by
  let T := polynomial F m
  let Q := reducedQuotient T C m c
  let U := addAligned W Q (succ w) (succ (succ c))
  have l : Γ ⊢[PRAAx] length U ≐ succ (w+succ (succ c)) :=
    (added_length _ _ _).eqTrans (by ipra_ring)
  exact paired_of_witness F m X Y Z A B C U a b c _ hm ha hb l hx hy hz
    (rewrite_product T m A B C W c w hm (monic_length _ _ _) (monic_head _ _ _) hc hw h)

#print axioms paired_modulo

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
