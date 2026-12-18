import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPrimitive
import IPRADerivations.Combinatorics.Vandermonde

/-! # The binomial expansion of (I + A)^r over rational matrices -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalBinomialPower

open_ipra

open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.Stirling (gle)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb gb_zero gb_above gb_pascal)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat matAdd_congr_matEq
  matAdd_zero_left matAdd_zero_right matMul_zero_right)
open RationalCyclicAction (power subst_power power_zero power_succ exchange)
open RationalDivision (rationalEq_of_eq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_one)
open RationalMatrixAlgebra
open RationalNaturalScaling (scalar_add scale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m r j : PTm n}

def term (A m r j : PTm n) := scaleMat (natCode (gb r j)) (power A m j) m m

ipra_subst term [subst_scaleMat,subst_natCode,gb,gle,binom,bden,quo,Products.fact,subst_power]

private def start : PTm 1 := zeroMat (sndT (var 0)) (sndT (var 0))
private def step : PTm 3 :=
  let m := sndT (var 2)
  let x := fstT (var 2)
  matAdd (var 1) (term (fstT x) m (sndT x) (var 0)) m m

def partialSum (A m r k : PTm n) := ap2 (rec2 start step) k (pairT (pairT A r) m)

ipra_subst partialSum

theorem sum_zero (A m r : PTm n) :
    Γ ⊢[PRAAx] partialSum A m r zero ≐ zeroMat m m := by
  ipra_eval [partialSum,start,subst_zeroMat]

theorem sum_succ (A m r k : PTm n) :
    Γ ⊢[PRAAx] partialSum A m r (succ k) ≐ matAdd (partialSum A m r k) (term A m r k) m m := by
  ipra_eval [partialSum,step,subst_matAdd,subst_term]

theorem term_zero (A m r : PTm n) :
    Γ ⊢[PRAAx] matEq (term A m r zero) (identityMat m) m m := by
  unfold term
  ipra_rw [gb_zero,power_zero] using [subst_matEq,subst_scaleMat,subst_natCode]
  exact scaleMat_one _ _ _

theorem sum_one (A m r : PTm n) :
    Γ ⊢[PRAAx] matEq (partialSum A m r one) (identityMat m) m m := by
  ipra_rw [sum_succ,sum_zero] using [subst_matEq,subst_matAdd]
  exact matEq_trans (matAdd_zero_left _ _ _) (term_zero _ _ _)

theorem term_pascal (A m r j : PTm n) :
    Γ ⊢[PRAAx] matEq (term A m (succ r) (succ j))
      (matAdd (term A m r (succ j)) (matMul A (term A m r j) m m m) m m) m m := by
  unfold term
  ipra_rw [gb_pascal,power_succ] using [subst_matEq,subst_matAdd,subst_matMul,subst_scaleMat,
    subst_natCode]
  apply matEq_symm
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (scaleMat_mul_left _ _ _ _ _ _)) ?_
  exact matEq_trans (scalar_add _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_add _ _)) (matEq_refl _ _ _))

theorem sum_pascal (A m r k : PTm n) :
    Γ ⊢[PRAAx] matEq (partialSum A m (succ r) (succ k))
      (matAdd (partialSum A m r (succ k)) (matMul A (partialSum A m r k) m m m) m m) m m := by
  ipra_binduct k using [subst_matEq,subst_partialSum,subst_matAdd,subst_matMul]
  · ipra_rw [sum_zero A m r] using [subst_matEq,subst_matAdd,subst_matMul]
    exact matEq_trans (sum_one _ _ _) (matEq_symm (matEq_trans
      (matAdd_congr_matEq (sum_one _ _ _) (matMul_zero_right _ _ _ _)) (matAdd_zero_right _ _ _)))
  · ipra_step [ih] using [subst_matEq,subst_partialSum,subst_matAdd,subst_matMul]
    ipra_scope j sh _
    ipra_rw [sum_succ (sh A) (sh m) (succ (sh r)) (succ j),
      sum_succ (sh A) (sh m) (sh r) (succ j)] using [subst_matEq,subst_matAdd]
    refine matEq_trans (matAdd_congr_matEq ih (term_pascal _ _ _ _)) ?_
    refine matEq_trans (exchange _ _ _ _ _ _) (matAdd_congr_matEq (matEq_refl _ _ _) ?_)
    exact matEq_symm (matEq_trans (matMul_congr_right _ _ _ _ (matEq_of_eq (sum_succ _ _ _ _)))
      (matMul_add_right _ _ _ _ _ _))

theorem sum_above (A m r : PTm n) :
    Γ ⊢[PRAAx] matEq (partialSum A m r (succ (succ r))) (partialSum A m r (succ r)) m m := by
  ipra_rw [sum_succ A m r (succ r)] using [subst_matEq]
  unfold term
  ipra_rw [gb_above (le_refl (succ r))] using [subst_matEq,subst_matAdd,subst_scaleMat,subst_natCode]
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (scale_zero _ _ _)) (matAdd_zero_right _ _ _)

theorem expansion (A m r : PTm n) :
    Γ ⊢[PRAAx] matEq (partialSum A m r (succ r))
      (power (matAdd (identityMat m) A m m) m r) m m := by
  ipra_binduct r using [subst_matEq,subst_partialSum,subst_power,subst_matAdd,subst_identityMat]
  · ipra_rw [power_zero] using [subst_matEq]
    exact sum_one _ _ _
  · ipra_step [ih] using [subst_matEq,subst_partialSum,subst_power,subst_matAdd,subst_identityMat]
    ipra_rw [power_succ] using [subst_matEq]
    refine matEq_trans (sum_pascal _ _ _ _) (matEq_trans ?_ (matEq_symm (matMul_add_left _ _ _ _ _ _)))
    exact matAdd_congr_matEq (matEq_trans (sum_above _ _ _)
      (matEq_trans ih (matEq_symm (matMul_id_left _ _ _)))) (matMul_congr_right _ _ _ _ ih)

#print axioms term_pascal
#print axioms sum_pascal
#print axioms expansion

end LeanProofs.IPRA.Analysis.RationalBinomialPower
