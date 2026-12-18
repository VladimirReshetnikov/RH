import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Blocks
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Validity

/-!
# Translating a sparse polynomial in one coordinate

At any matrix tuple X the translated polynomial evaluates to
the original polynomial with I added to Xₖ. This holds even
for matrices that do not commute.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixFamilies (blockExpansion sum_blocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {P X Y m s k t i d N : PTm n}

private theorem propagate (o : Γ ⊢[PRAAx] outside X Y s k) (a : Γ ⊢[PRAAx] bounded P s d N)
    (e : Γ ⊢[PRAAx] entry Y k ≐ matAdd (identityMat m) (entry X k) m m)
    (hi : Γ ⊢[PRAAx] lt i d) (ht : Γ ⊢[PRAAx] lt t s)
    (ih : Γ ⊢[PRAAx] lt k t ⟶ matEq (block m P X s d N k t i) (term m P Y t s i) m m)
    (later : Γ ⊢[PRAAx] lt k (succ t)) :
    Γ ⊢[PRAAx] matEq (block m P X s d N k (succ t) i) (term m P Y (succ t) s i) m m := by
  ipra_cases Order.lt_succ_cases later as [past,eq] with [o,a,e,hi,ht,ih]
  · exact block_next o hi ht past (ih.impE past)
  · ipra_rw [← eq] using [subst_matEq,subst_block,subst_term]
    exact block_start m o a e (lt_congr eq.eqSymm (.eqRefl _) ht) hi

theorem block_value (o : Γ ⊢[PRAAx] outside X Y s k) (a : Γ ⊢[PRAAx] bounded P s d N)
    (e : Γ ⊢[PRAAx] entry Y k ≐ matAdd (identityMat m) (entry X k) m m)
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] matEq (block m P X s d N k s i) (term m P Y s s i) m m := by
  suffices aux : ∀ {t}, (Γ ⊢[PRAAx] le t s) → (Γ ⊢[PRAAx] lt k t ⟶
      matEq (block m P X s d N k t i) (term m P Y t s i) m m) from (aux (le_refl _)).impE hk
  intro t ht
  ipra_binduct_upto t using [subst_matEq,subst_block,subst_term]
  · exact .impI (le_lt_absurd _ (zero_le _) Prf.hyp0)
  · ipra_step [ih,hl] with [o,a,e,hi,ht] using [subst_outside,subst_bounded,subst_entry,
      subst_matAdd,subst_identityMat,subst_matEq,subst_block,subst_term]
    exact .impI (propagate o.wk a.wk e.wk hi.wk (lt_of_lt_of_le hl ht).wk ih.wk Prf.hyp0)

theorem value_translate (o : Γ ⊢[PRAAx] outside X Y s k) (a : Γ ⊢[PRAAx] bounded P s d N)
    (e : Γ ⊢[PRAAx] entry Y k ≐ matAdd (identityMat m) (entry X k) m m)
    (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] matEq (value m (translate m P s d N k) X s (N*d)) (value m P Y s d) m m := by
  apply sum_blocks
  unfold blockExpansion
  ipra_enter [hi] with [o,a,e,hk] using [subst_outside,subst_bounded,subst_entry,subst_matAdd,
    subst_identityMat,subst_matEq,RationalMatrixFamilies.subst_chunk,subst_data,subst_translate,subst_inst2]
  exact matEq_trans (block_value o a e hi hk) (matEq_of_eq (terms_at _ _ _ _ _ _).eqSymm)

#print axioms block_value
#print axioms value_translate

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation
