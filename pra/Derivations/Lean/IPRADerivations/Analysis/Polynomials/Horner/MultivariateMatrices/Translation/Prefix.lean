import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Rows

/-!
# Reading the translated monomial up to the chosen coordinate

The prefix preceding coordinate k acquires only the binomial
scalar. At coordinate k move this scalar across the product to
recover the j-th term in the matrix binomial expansion.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction (power subst_power)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X Y m s k t i j d N : PTm n}

theorem unaffected (m E j : PTm n) (o : Γ ⊢[PRAAx] outside X Y s k)
    (ht : Γ ⊢[PRAAx] lt t s) (ne : Γ ⊢[PRAAx] neg (t ≐ k)) :
    Γ ⊢[PRAAx] factor m (replace E s k j) X t ≐ factor m E Y t := by
  exact congrAp2 _ (replace_miss E j ht ne) (Common.congrPairT (outside_at o ht ne) (.eqRefl m))

theorem prefix_scaled (m C E j : PTm n) (o : Γ ⊢[PRAAx] outside X Y s k)
    (hk : Γ ⊢[PRAAx] lt k s) (ht : Γ ⊢[PRAAx] le t k) :
    Γ ⊢[PRAAx] matEq
      (monomial m (scaleMat (scale E k j) C m m) (replace E s k j) X s t)
      (scaleMat (scale E k j) (monomial m C E Y s t) m m) m m := by
  ipra_binduct_upto t using [subst_matEq,subst_monomial,subst_scaleMat,subst_scale,subst_replace]
  · ipra_rw [monomial_zero,monomial_zero] using [subst_matEq,subst_scaleMat]
    exact matEq_refl _ _ _
  · ipra_step [ih,hi] with [o,hk,ht] using [subst_outside,subst_matEq,subst_monomial,subst_scaleMat,
      subst_scale,subst_replace]
    have l := lt_of_lt_of_le hi ht
    have b := lt_of_lt_of_le l (le_of_lt hk)
    have ne := Common.ne_of_lt b
    ipra_rw [include_factor _ _ _ _ ne,include_factor _ _ _ _ ne,
      unaffected _ _ _ o b (Common.ne_of_lt l)] using [subst_matEq,subst_scaleMat,subst_matMul]
    exact matEq_trans (matMul_congr_left _ _ _ _ ih) (scaleMat_mul_right _ _ _ _ _ _)

theorem binomial_factor (m C E j : PTm n) (o : Γ ⊢[PRAAx] outside X Y s k)
    (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] matEq
      (monomial m (scaleMat (scale E k j) C m m) (replace E s k j) X s (succ k))
      (matMul (monomial m C E Y s k) (RationalBinomialPower.term (entry X k) m (entry E k) j)
        m m m) m m := by
  ipra_rw [include_factor _ _ _ _ (Common.ne_of_lt hk)] using [subst_matEq]
  unfold factor
  ipra_rw [replace_hit E j hk] using [subst_matEq,subst_matMul,subst_power]
  exact matEq_trans (matMul_congr_left _ _ _ _ (prefix_scaled m C E j o hk (le_refl _)))
    (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))

theorem translated_term (m P X s k t : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j N) :
    let E := exponents P i
    Γ ⊢[PRAAx] term m (translate m P s d N k) X t s (N*i+j) ≐
      monomial m (scaleMat (scale E k j) (coefficient P i) m m) (replace E s k j) X s t := by
  have q := projections (translate_at m P s k hi hj)
  dsimp only [term]
  ipra_rw [q.andE₁,q.andE₂] using [subst_monomial]

theorem translated_prefix (m P : PTm n) (o : Γ ⊢[PRAAx] outside X Y s k)
    (hk : Γ ⊢[PRAAx] lt k s) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (term m (translate m P s d N k) X (succ k) s (N*i+j))
      (matMul (term m P Y k s i)
        (RationalBinomialPower.term (entry X k) m (entry (exponents P i) k) j) m m m) m m :=
  matEq_trans (matEq_of_eq (translated_term _ _ _ _ _ _ hi hj)) (binomial_factor _ _ _ _ o hk)

theorem translated_next (m P : PTm n) (o : Γ ⊢[PRAAx] outside X Y s k)
    (ht : Γ ⊢[PRAAx] lt t s) (past : Γ ⊢[PRAAx] lt k t)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j N) :
    let Q := translate m P s d N k
    Γ ⊢[PRAAx] term m Q X (succ t) s (N*i+j) ≐
      matMul (term m Q X t s (N*i+j)) (factor m (exponents P i) Y t) m m m := by
  have ne := Order.ne_symm (Common.ne_of_lt past)
  dsimp only
  ipra_rw [translated_term _ _ _ _ _ _ hi hj,translated_term _ _ _ _ _ _ hi hj,
    include_factor _ _ _ _ (Common.ne_of_lt ht),unaffected _ _ _ o ht ne] using [subst_matMul]

#print axioms unaffected
#print axioms prefix_scaled
#print axioms binomial_factor
#print axioms translated_term
#print axioms translated_prefix
#print axioms translated_next

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation
