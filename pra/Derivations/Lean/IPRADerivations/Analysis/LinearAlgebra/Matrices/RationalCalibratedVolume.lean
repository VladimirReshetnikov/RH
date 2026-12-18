import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCalibratedDiagram

/-! # Comparing the terminal determinants of two calibrated diagrams

Cancel the starting metric on each side before taking the quotient.
The remaining factors are the square product, the common step factor
to the chain length and the product of the individual determinants.
Only the denominator family must be nonsingular. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalChainVolume (scaledChain)
open RationalDeterminantGramMatrix (determinant_transpose)
open RationalDivision (divide divide_of_product divide_rationalEq_congr rationalEq_multiply_congr
  rationalEq_of_eq rationalEq_refl rationalEq_trans)
open RationalLiftChainExchange (matProd ratProd subst_ratProd nonzero_ratProd detBody
  determinant_matProd triProd subst_triProd triProd_regular triangleRegular)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (determinant_scaleMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value_multiply value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S T : PTm 2} {C F : PTm 3}
  {d H e G r : PTm 1} {m x y : PTm n}

def amount (S : PTm 2) (C : PTm 3) (d q : PTm 1) (m x : PTm n) :=
  multiply (power (multiply (triProd C zero m x) (power (readAt q x) m)) (readAt d x))
    (ratProd (detBody S d) m x)

ipra_subst amount [subst_multiply,subst_power,subst_readAt,subst_triProd,subst_ratProd,PTm.subst_zero]

theorem terminal_det (C : PTm 3) (H q : PTm 1) (s : Γ ⊢[PRAAx] commuting S d m x) :
    let b := readAt d x
    Γ ⊢[PRAAx] rationalEq (determinant (node (steps (common q) S d) C d H zero m x) b)
      (multiply (amount S C d q m x) (determinant (readAt H x) b)) := by
  intro b
  let M := scaledChain S d (triProd C zero m x) (readAt q x) m x
  refine rationalEq_trans (determinant_congr_matEq _ _ _ (common_form C H q s))
    (rationalEq_trans (determinant_matMul _ _ _) (rationalEq_multiply_congr ?_ (rationalEq_refl _)))
  exact rationalEq_trans (determinant_transpose M b) (rationalEq_trans (determinant_scaleMat _ _ _)
    (rationalEq_multiply_congr (rationalEq_refl _) (determinant_matProd S d m x)))

theorem calibrated_amount (A B : PTm 2) (C : PTm 3) (q : PTm 1)
    (s : Γ ⊢[PRAAx] commuting S d m x)
    (h : Γ ⊢[PRAAx] nonzero (determinant (readAt H x) (readAt d x))) :
    Γ ⊢[PRAAx] rationalEq ((calibrated S C d H A B q).ratio (identityMat (readAt d x)) m x)
      (amount S C d q m x) := by
  have e := ratio_eq (steps (common q) S d) A B C q m h
  dsimp only [diagram,RationalChainVolume.Diagram.ratio] at e
  dsimp only [calibrated,RationalChainVolume.Diagram.ratio]
  exact rationalEq_trans (rationalEq_of_eq e.eqSymm) (divide_of_product h (terminal_det C H q s))

theorem amount_nonzero {q : PTm 1} (c : Γ ⊢[PRAAx] triangleRegular C m x)
    (hq : Γ ⊢[PRAAx] nonzero (readAt q x))
    (a : Γ ⊢[PRAAx] regular (detBody S d) m x) :
    Γ ⊢[PRAAx] nonzero (amount S C d q m x) := by
  have scales := (value_multiply two _ _ prime_two (triProd_regular c)
    (value_power two _ m prime_two hq).andE₁).andE₁
  exact (value_multiply two _ _ prime_two (value_power two _ _ prime_two scales).andE₁
    (nonzero_ratProd _ _ _ a)).andE₁

theorem calibrated_ratio (A B A' B' : PTm 2) (C : PTm 3) (q : PTm 1)
    (s : Γ ⊢[PRAAx] commuting S d m x) (t : Γ ⊢[PRAAx] commuting T e m y)
    (h : Γ ⊢[PRAAx] nonzero (determinant (readAt H x) (readAt d x)))
    (g : Γ ⊢[PRAAx] nonzero (determinant (readAt G y) (readAt e y)))
    (f : Γ ⊢[PRAAx] triangleRegular F m y) (hr : Γ ⊢[PRAAx] nonzero (readAt r y))
    (a : Γ ⊢[PRAAx] regular (detBody T e) m y) :
    Γ ⊢[PRAAx] divide ((calibrated S C d H A B q).ratio (identityMat (readAt d x)) m x)
      ((calibrated T F e G A' B' r).ratio (identityMat (readAt e y)) m y) ≐
        divide (amount S C d q m x) (amount T F e r m y) := by
  have right := calibrated_amount A' B' F r t g
  exact divide_rationalEq_congr (nonzero_of_rationalEq (amount_nonzero f hr a) right)
    (calibrated_amount A B C q s h) right

#print axioms terminal_det
#print axioms calibrated_amount
#print axioms amount_nonzero
#print axioms calibrated_ratio

end LeanProofs.IPRA.Analysis.RationalPulledMetric
