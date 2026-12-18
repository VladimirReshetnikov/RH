import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Prefix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageMultiplication

/-!
# Summing the N translated copies of a monomial

At the translated coordinate the binomial theorem gives the
desired equality of products. Every subsequent factor is the
same for all N copies and can be pulled out on the right.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBinomialPower (inputs subst_inputs expansion_upto)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (subst_power)
open RationalMatrixAlgebra
open RationalMatrixAverages (factors factors_sum)
open RationalMatrixFamilies (shifted shifted_at chunk subst_chunk)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {P X Y m s k t i j d N : PTm n}

def packed (m P X s d N k t : PTm n) := data m (translate m P s d N k) X t s
ipra_subst packed [subst_data,subst_translate]

def block (m P X s d N k t i : PTm n) :=
  chunk terms m (packed m P X s d N k t) (N*i) N
ipra_subst block [subst_chunk,subst_packed]

theorem block_at (m P X s d N k t i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (shifted terms) j (pairT (N*i) (packed m P X s d N k t)) ≐
      term m (translate m P s d N k) X t s (N*i+j) :=
  (shifted_at _ _ _ _).eqTrans (terms_at _ _ _ _ _ _)

private theorem binomial (m P N : PTm n) (o : Γ ⊢[PRAAx] outside X Y s k)
    (hk : Γ ⊢[PRAAx] lt k s) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] factors RationalBinomialPower.terms (shifted terms)
      (term m P Y k s i) (identityMat m) m m N
      (inputs (entry X k) m (entry (exponents P i) k))
      (pairT (N*i) (packed m P X s d N k (succ k))) := by
  unfold factors
  ipra_enter [hj] with [o,hk,hi] using [subst_matEq,subst_matMul,subst_term,subst_identityMat,
    subst_inst2,subst_inputs,subst_entry,subst_exponents,subst_packed,subst_outside]
  ipra_rw [RationalBinomialPower.terms_at,block_at] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_id_right _ _ _) (matEq_symm (translated_prefix _ _ o hk hi hj))

theorem block_start (m : PTm n) (o : Γ ⊢[PRAAx] outside X Y s k)
    (a : Γ ⊢[PRAAx] bounded P s d N)
    (e : Γ ⊢[PRAAx] entry Y k ≐ matAdd (identityMat m) (entry X k) m m)
    (hk : Γ ⊢[PRAAx] lt k s) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (block m P X s d N k (succ k) i) (term m P Y (succ k) s i) m m := by
  have b := (factors_sum (binomial m P N o hk hi) N).impE (le_refl _)
  have q := expansion_upto (entry X k) m (bounded_at a hi hk)
  refine matEq_trans (matEq_symm b) (matEq_trans (matMul_id_right _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ q) ?_))
  unfold term
  ipra_rw [include_factor _ _ _ _ (Common.ne_of_lt hk)] using [subst_matEq]
  unfold factor
  ipra_rw [e] using [subst_matEq,subst_matMul,subst_power]
  exact matEq_refl _ _ _

private theorem later (m P N : PTm n) (o : Γ ⊢[PRAAx] outside X Y s k)
    (hi : Γ ⊢[PRAAx] lt i d) (ht : Γ ⊢[PRAAx] lt t s) (past : Γ ⊢[PRAAx] lt k t) :
    Γ ⊢[PRAAx] factors (shifted terms) (shifted terms)
      (identityMat m) (factor m (exponents P i) Y t) m m N
      (pairT (N*i) (packed m P X s d N k t)) (pairT (N*i) (packed m P X s d N k (succ t))) := by
  unfold factors
  ipra_enter [hj] with [o,hi,ht,past] using [subst_matEq,subst_matMul,subst_identityMat,subst_factor,
    subst_exponents,subst_inst2,subst_packed,subst_outside]
  ipra_rw [block_at,block_at] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_left _ _ _))
    (matEq_of_eq (translated_next _ _ o ht past hi hj).eqSymm)

theorem block_next (o : Γ ⊢[PRAAx] outside X Y s k) (hi : Γ ⊢[PRAAx] lt i d)
    (ht : Γ ⊢[PRAAx] lt t s) (past : Γ ⊢[PRAAx] lt k t)
    (ih : Γ ⊢[PRAAx] matEq (block m P X s d N k t i) (term m P Y t s i) m m) :
    Γ ⊢[PRAAx] matEq (block m P X s d N k (succ t) i) (term m P Y (succ t) s i) m m := by
  have e := (factors_sum (later m P N o hi ht past) N).impE (le_refl _)
  exact matEq_trans (matEq_symm e) (matEq_trans
    (matMul_congr_left _ _ _ _ (matEq_trans (matMul_id_left _ _ _) ih))
    (matEq_of_eq (include_factor _ _ _ _ (Common.ne_of_lt ht)).eqSymm))

#print axioms block_at
#print axioms block_start
#print axioms block_next

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation
