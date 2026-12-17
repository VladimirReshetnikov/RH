import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueTable

/-! # Polynomial quotient certificates for residue congruences

Add the supplied quotient to the quotient computed for the second
polynomial. This gives congruences on rational entries, rectangular
tables and products without requiring reduced inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMonicResidues

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMonicProductRemainder (productDecomposition)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder reduction_evaluation
  quotient_length remainder_length remainder_canonical subst_reducedRemainder subst_reducedQuotient)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (added_length subst_added subst_leftPad)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr qmul_congr)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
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

theorem rewrite_product (F m A B C W c w : PTm n)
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
    subst_reducedRemainder,subst_reducedQuotient,subst_added,subst_leftPad]
  ipra_scope z sh Δ shifting [F,C,W,m,c,w]
  have e := reduction_evaluation F' C' m' c' z hm hf he hc
  have b := add_aligned_value W' (reducedQuotient F' C' m' c') (succ w') (succ (succ c')) z
    hw (quotient_length F' C' m' (succ c'))
  have q := distribute _ _ _ _ _ _ e b
  exact h.allOpen.eqTrans q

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

def rowWitness (F m A B d k W w i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift k) ⟶
  length (cell (Syn.shift W) (Syn.shift i) (var 0)) ≐ succ (Syn.shift w) ⋏
  difference (polynomial (Syn.shift F) (Syn.shift m))
    (coefficients (cell (Syn.shift A) (Syn.shift i) (var 0)) (succ (Syn.shift d)))
    (coefficients (cell (Syn.shift B) (Syn.shift i) (var 0)) (succ (Syn.shift d)))
    (cell (Syn.shift W) (Syn.shift i) (var 0)))

theorem stack (F m A B d h k W w : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      rowWitness (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift B) (Syn.shift d)
        (Syn.shift k) (Syn.shift W) (Syn.shift w) (var 0))) :
    Γ ⊢[PRAAx] entries F m A B d h k := by
  unfold entries line
  ipra_enter [hi] with [hm] using [subst_image,subst_cell]
  have e := src.allOpen.wk.impE hi
  ipra_enter [hj] with [hm] using [subst_image,subst_cell]
  have v := e.allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift] at v
  have g := v.wk.impE hj
  exact image_of_difference _ _ _ _ _ _ _ _ hm g.andE₁ g.andE₂

#print axioms rewrite_product
#print axioms image_of_difference
#print axioms stack

end LeanProofs.IPRA.Analysis.RationalMonicResidues
