import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFrameRatio

/-! A polynomial difference divisible by the field equation is
sufficient for the rational entry test on the original trace stack. -/

set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder reduction_evaluation
  quotient_length remainder_length remainder_canonical subst_reducedRemainder subst_reducedQuotient)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (added_length subst_added subst_leftPad)
open GaussianRationalSyntheticDivision (qone subst_qone)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
open private addAligned add_aligned_value from IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicProductRemainder
open private distribute from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFrameQuotient

variable {n : ℕ} {Γ : List (Fm PTm n)}

def difference (T A B W : PTm n) : Fm PTm n := .all
  (evaluate (Syn.shift A) (var 0) ≐ qadd
    (qmul (evaluate (Syn.shift T) (var 0)) (evaluate (Syn.shift W) (var 0))) (evaluate (Syn.shift B) (var 0)))

ipra_subst difference [Syn.subst_shift,Syn.shift_subst]

private theorem witness (T A B W m a b w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] length T ≐ succ m) (he : Γ ⊢[PRAAx] entry T zero ≐ qone)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ b)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w) (h : Γ ⊢[PRAAx] difference T A B W) :
    Γ ⊢[PRAAx] sameDecomposition T (reducedQuotient T A m a)
      (addAligned W (reducedQuotient T B m b) (succ w) (succ (succ b)))
      (reducedRemainder T A m a) (reducedRemainder T B m b) := by
  unfold sameDecomposition
  ipra_enter with [hm,hf,he,ha,hb,hw] using [addAligned,subst_length,subst_entry,subst_qone,
    subst_reducedQuotient,subst_reducedRemainder,subst_added,subst_leftPad]
  ipra_scope z sh Δ shifting [T,A,B,W,m,a,b,w]
  have x := reduction_evaluation T' A' m' a' z hm hf he ha
  have y := reduction_evaluation T' B' m' b' z hm hf he hb
  have g := add_aligned_value W' (reducedQuotient T' B' m' b') (succ w') (succ (succ b')) z
    hw (quotient_length T' B' m' (succ b'))
  exact x.eqSymm.eqTrans (h.allOpen.eqTrans (distribute _ _ _ _ _ _ y g))

theorem image_of_difference (F m A B d e W w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (h : Γ ⊢[PRAAx] difference (polynomial F m) (coefficients A (succ d)) (coefficients B (succ e)) W) :
    Γ ⊢[PRAAx] image F m A d ≐ image F m B e := by
  let T := polynomial F m
  let X := coefficients A (succ d)
  let Y := coefficients B (succ e)
  let V := addAligned W (reducedQuotient T Y m e) (succ w) (succ (succ e))
  have l : Γ ⊢[PRAAx] length V ≐ succ (w+succ (succ e)) :=
    (added_length _ _ _).eqTrans (by ipra_ring)
  apply code
  exact remainder_coefficients_unique_lengths T (reducedQuotient T X m d) V _ _ m
    (succ d) _ (monic_length _ _ _) (monic_head _ _ _) (quotient_length _ _ _ _) l
    (remainder_length _ _ _ _) (remainder_length _ _ _ _) (remainder_canonical _ _ _ _)
    (remainder_canonical _ _ _ _) (witness T X Y W m d e w hm (monic_length _ _ _)
      (monic_head _ _ _) (coefficients_length _ _) (coefficients_length _ _) hw h)

#print axioms image_of_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
