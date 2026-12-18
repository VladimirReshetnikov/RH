import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalScaledProducts
import IPRADerivations.Analysis.RationalArithmetic.ProportionalProducts

/-! # Gram determinants of chains with a common scalar

Write the chain Gram matrix as (c qᴺ) times a product of square
operators Rᵢ. If the individual volumes are Dᵢ = (Aᵢ q)ᵏ det Rᵢ,
the full volume is (c / ∏ Aᵢ)ᵏ ∏ Dᵢ. A nonsingular initial metric
can also be divided out. No commutation of the Rᵢ is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide subst_divide divide_of_product rationalEq_refl rationalEq_of_eq
  rationalEq_trans rationalEq_multiply_congr)
open RationalLiftChainExchange (matProd subst_matProd detBody inst2_detBody
  determinant_matProd)
open RationalLiftChainExchange renaming inst1 → dimAt, subst_inst1 → subst_dimAt
open RationalLocalInversion (scaleMat subst_scaleMat determinant_scaleMat)
open RationalMatrixAlgebra (matMul matEq determinant_matMul determinant_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular)
open RationalScaledProducts (factors subst_factors normalized_product)
open RationalScalarDeterminantGaussianEmbedding (product subst_product determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {A R D : PTm 2} {d : PTm 1} {B G c q N x : PTm n}

def scaledChain (R : PTm 2) (d : PTm 1) (c q N x : PTm n) :=
  scaleMat (multiply c (power q N)) (matProd R d N x) (dimAt d x) (dimAt d x)

def individual (A R D : PTm 2) (d : PTm 1) (q N x : PTm n) :=
  factors A (detBody R d) D q (dimAt d x) N x

def volume (A D : PTm 2) (c k N x : PTm n) :=
  multiply (power (divide c (product A N x)) k) (product D N x)

ipra_subst scaledChain [subst_scaleMat,subst_multiply,subst_power,subst_matProd,subst_dimAt]
ipra_subst individual [subst_factors,subst_dimAt]
ipra_subst volume [subst_multiply,subst_power,subst_divide,subst_product]

theorem individual_of_entries
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (inst2 D (var 0) (Syn.shift x))
        (multiply (power (multiply (inst2 A (var 0) (Syn.shift x)) (Syn.shift q)) (dimAt d (Syn.shift x)))
          (determinant (inst2 R (var 0) (Syn.shift x)) (dimAt d (Syn.shift x)))))) :
    Γ ⊢[PRAAx] individual A R D d q N x := by
  simpa only [individual,factors,Syn.shift,subst_dimAt,inst2_detBody] using h

theorem individual_of_matrices {M : PTm 2}
    (h : let k := dimAt d (Syn.shift x)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
        matEq (inst2 M (var 0) (Syn.shift x))
          (scaleMat (multiply (inst2 A (var 0) (Syn.shift x)) (Syn.shift q))
            (inst2 R (var 0) (Syn.shift x)) k k) k k)) :
    Γ ⊢[PRAAx] individual A R (detBody M d) d q N x := by
  apply individual_of_entries
  ipra_enter [hi]
  rw [inst2_detBody]
  exact rationalEq_trans (determinant_congr_matEq _ _ _ (h.allOpen.wk.impE hi))
    (determinant_scaleMat _ _ _)

theorem normalized_determinant {M : PTm n} {k : PTm n}
    (hb : Γ ⊢[PRAAx] nonzero (determinant B k))
    (h : Γ ⊢[PRAAx] matEq G (matMul B M k k k) k k) :
    Γ ⊢[PRAAx] rationalEq (divide (determinant G k) (determinant B k)) (determinant M k) :=
  divide_of_product hb (rationalEq_trans (determinant_congr_matEq _ _ k h)
    (rationalEq_trans (determinant_matMul B M k) (rationalEq_of_eq (multiply_commutative _ _))))

variable (ha : Γ ⊢[PRAAx] regular A N x)
  (hd : Γ ⊢[PRAAx] individual A R D d q N x)

include ha hd

theorem determinant_scaledChain (c : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (scaledChain R d c q N x) (dimAt d x))
      (volume A D c (dimAt d x) N x) := by
  have nz := RationalLiftChainExchange.nonzero_ratProd A N x ha
  exact rationalEq_trans (determinant_scaleMat _ _ _)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (determinant_matProd R d N x))
      (rationalEq_of_eq (normalized_product c hd nz)))

theorem determinant_chain
    (h : Γ ⊢[PRAAx] matEq G (scaledChain R d c q N x) (dimAt d x) (dimAt d x)) :
    Γ ⊢[PRAAx] rationalEq (determinant G (dimAt d x)) (volume A D c (dimAt d x) N x) :=
  rationalEq_trans (determinant_congr_matEq _ _ _ h) (determinant_scaledChain ha hd c)

theorem determinant_chain_metric
    (hb : Γ ⊢[PRAAx] nonzero (determinant B (dimAt d x)))
    (h : let k := dimAt d x
      Γ ⊢[PRAAx] matEq G (matMul B (scaledChain R d c q N x) k k k) k k) :
    let k := dimAt d x
    Γ ⊢[PRAAx] rationalEq (divide (determinant G k) (determinant B k)) (volume A D c k N x) :=
  rationalEq_trans (normalized_determinant hb h) (determinant_scaledChain ha hd c)

#print axioms individual_of_entries
#print axioms individual_of_matrices
#print axioms normalized_determinant
#print axioms determinant_scaledChain
#print axioms determinant_chain
#print axioms determinant_chain_metric

end LeanProofs.IPRA.Analysis.RationalChainVolume
