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
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalHorner (qmul qadd evaluate subst_evaluate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalMonicProductRemainder (productDecomposition)
open GaussianRationalMonicReduction (reducedQuotient reduction_evaluation quotient_length)
open GaussianRationalPolynomialBuffers (added_length)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalMonicExactEmbeddingCap (polynomial)
open TerminalIndexSplit (paired paired_of_witness represents)
open private addAligned add_aligned_value from IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicProductRemainder

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem distribute (f g a b c r : PTm n)
    (h : Γ ⊢[PRAAx] c ≐ qadd (qmul f b) r)
    (e : Γ ⊢[PRAAx] g ≐ qadd a b) :
    Γ ⊢[PRAAx] qadd (qmul f a) c ≐ qadd (qmul f g) r := by
  have u := (qmul_congr (.eqRefl f) e).eqTrans (qmul_add f a b)
  exact (qadd_congr (.eqRefl (qmul f a)) h).eqTrans
    ((qadd_associative (qmul f a) (qmul f b) r).eqSymm.eqTrans
      (qadd_congr u.eqSymm (.eqRefl r)))

private theorem rewrite_product (F m A B C W c w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] length F ≐ succ m)
    (he : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hc : Γ ⊢[PRAAx] length C ≐ succ c)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (h : Γ ⊢[PRAAx] productDecomposition F A B W C) :
    Γ ⊢[PRAAx] productDecomposition F A B
      (addAligned W (reducedQuotient F C m c) (succ w) (succ (succ c)))
      (GaussianRationalMonicReduction.reducedRemainder F C m c) := by
  unfold productDecomposition
  ipra_enter with [hm,hf,he,hc,hw] using [addAligned,subst_length,subst_entry,subst_qone,
    GaussianRationalMonicReduction.subst_reducedRemainder,GaussianRationalMonicReduction.subst_reducedQuotient,
    GaussianRationalPolynomialBuffers.subst_added,GaussianRationalPolynomialBuffers.subst_leftPad]
  ipra_scope z sh Δ shifting [F,C,W,m,c,w]
  have e := reduction_evaluation F' C' m' c' z hm hf he hc
  have b := add_aligned_value W' (reducedQuotient F' C' m' c') (succ w') (succ (succ c')) z
    hw (quotient_length F' C' m' (succ c'))
  have q := distribute _ _ _ _ _ _ e b
  exact h.allOpen.eqTrans q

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
