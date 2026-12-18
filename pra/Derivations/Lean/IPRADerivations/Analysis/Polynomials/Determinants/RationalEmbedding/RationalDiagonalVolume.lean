import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDiagonal
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueRing
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-! # Determinant multiplier for a pair of uniform prefix scalings

Scale k columns on each side by two rational constants. The product
of the diagonal determinants is constant even if the polynomial
buffers have different degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminant (determinant subst_determinant)
open GaussianRationalHorner (evaluate)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RationalArithmetic (multiply subst_multiply)
open RationalConstantMatrix (buffer subst_buffer buffer_evaluation)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)
open RationalMonicResidues (multiplies)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable subst_embeddedTable)
open RationalScalarPowerGaussianEmbedding (power power_embedding subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem RationalMonicResidues.multiplies_pair {A B C X Y Z : PTm n}
    (left : Γ ⊢[PRAAx] multiplies X A B) (right : Γ ⊢[PRAAx] multiplies B Y C)
    (eq : Γ ⊢[PRAAx] multiplies X Y Z) :
    Γ ⊢[PRAAx] multiplies A Z C := by
  unfold multiplies
  ipra_enter
  exact (qmul_congr (.eqRefl _) eq.allOpen.eqSymm).eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr ((qmul_commutative _ _).eqTrans left.allOpen) (.eqRefl _)).eqTrans right.allOpen))

namespace RationalPolynomialDiagonal

variable {k l : PTm n}

def amount (x y k : PTm n) := multiply (power x k) (power y k)
def block (x d k l : PTm n) := diagonal (buffer x d) d k l
def blockDet (x d k l : PTm n) := determinant (embeddedTable (block x d k l) l d) l d

ipra_subst amount [subst_multiply,subst_power]
ipra_subst block [subst_diagonal,subst_buffer]
ipra_subst blockDet [subst_determinant,subst_embeddedTable,subst_block]

theorem block_evaluation (x d z : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] evaluate (blockDet x d k l) z ≐ embed (power x k) :=
  (determinant_evaluation _ _ _ _ _ hk).eqTrans
    ((congrAp2 GaussianRationalReciprocal.powerF (.eqRefl k) (buffer_evaluation x d z)).eqTrans
      (power_embedding x k).eqSymm)

theorem blocks_multiply (x y d e Z : PTm n) (hk : Γ ⊢[PRAAx] le k l)
    (h : Γ ⊢[PRAAx] Fm.all (evaluate (Syn.shift Z) (var 0) ≐ embed (Syn.shift (amount x y k)))) :
    Γ ⊢[PRAAx] multiplies (blockDet x d k l) (blockDet y e k l) Z := by
  unfold multiplies
  ipra_enter with [hk] using [subst_blockDet]
  have t := h.allOpen
  simp only [Syn.shift,subst_amount] at t
  exact (qmul_congr (block_evaluation _ _ _ hk) (block_evaluation _ _ _ hk)).eqTrans
    ((embed_multiply _ _).eqSymm.eqTrans t.eqSymm)

#print axioms RationalMonicResidues.multiplies_pair
#print axioms block_evaluation
#print axioms blocks_multiply

end RationalPolynomialDiagonal

end LeanProofs.IPRA.Analysis
