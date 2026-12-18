import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCalibratedVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangleCorner

/-! # Terminal forms and relative volumes including a level factor

The level factor Z may vary with the input independently of all the
individual volumes. Placing it in the corner of the triangle changes
the final form by a factor Z, hence the relative determinant by Z^d.
The starting metric and the individual comparison matrices stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalChainVolume (scalar scaledChain)
open RationalDivision (divide multiply_rationalEq_congr rationalEq_refl rationalEq_trans)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftChainExchange (corner corner_regular product_with_corner triProd subst_triProd
  ratProd subst_ratProd detBody triangleRegular)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S T A B : PTm 2} {C F : PTm 3}
  {d H e G r Z W : PTm 1} {m x y : PTm n}

def levelAmount (S : PTm 2) (C : PTm 3) (d q Z : PTm 1) (m x : PTm n) :=
  let c := multiply (readAt Z x) (triProd C zero m x)
  multiply (power (multiply c (power (readAt q x) m)) (readAt d x)) (ratProd (detBody S d) m x)

ipra_subst levelAmount [subst_multiply,subst_power,subst_readAt,subst_triProd,subst_ratProd,
  PTm.subst_zero]

theorem level_tests (q : PTm 1) (s : Γ ⊢[PRAAx] commuting S d m x)
    (h : Γ ⊢[PRAAx] nonzero (determinant (readAt H x) (readAt d x)))
    (a : Γ ⊢[PRAAx] regular A m x) (b : Γ ⊢[PRAAx] regular (detBody B d) m x)
    (z : Γ ⊢[PRAAx] nonzero (readAt Z x)) (c : Γ ⊢[PRAAx] triangleRegular C m x) :
    Γ ⊢[PRAAx] (calibrated S (multiply (corner Z) C) d H A B q).tests (readAt d x)
      (identityMat (readAt d x)) scalarOne m x :=
  calibrated_tests q s h a b (corner_regular z c)

theorem level_scalar (Z : PTm 1) (C : PTm 3) (x : PTm n) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] rationalEq (scalar (multiply (corner Z) C) scalarOne m x)
      (multiply (readAt Z x) (triProd C zero m x)) :=
  rationalEq_trans (calibrated_scalar _ _ _) (product_with_corner Z C x hm)

private theorem factor (Z q : PTm 1) (C : PTm 3) (x : PTm n) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] multiply (triProd (multiply (corner Z) C) zero m x) (power (readAt q x) m) ≐
      multiply (multiply (readAt Z x) (triProd C zero m x)) (power (readAt q x) m) :=
  multiply_rationalEq_congr (product_with_corner Z C x hm) (rationalEq_refl _)

theorem level_form (C : PTm 3) (H q Z : PTm 1) (hm : Γ ⊢[PRAAx] le two m)
    (s : Γ ⊢[PRAAx] commuting S d m x) :
    let b := readAt d x
    let c := multiply (readAt Z x) (triProd C zero m x)
    let M := scaledChain S d c (readAt q x) m x
    Γ ⊢[PRAAx] matEq (node (steps (common q) S d) (multiply (corner Z) C) d H zero m x)
      (matMul (transpose M b b) (readAt H x) b b b) b b := by
  intro b c M
  refine matEq_trans (common_form (multiply (corner Z) C) H q s) ?_
  dsimp only [M,c,scaledChain]
  exact matMul_congr_left _ _ _ _ (RationalLocalOptimalCarry.transpose_congr_matEq
    (RationalLocalInversion.scaleMat_congr_matEq
      (RationalDivision.rationalEq_of_eq (factor Z q C x hm)) (matEq_refl _ _ _)))

theorem level_amount (S : PTm 2) (C : PTm 3) (d q Z : PTm 1) (x : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] amount S (multiply (corner Z) C) d q m x ≐ levelAmount S C d q Z m x := by
  exact RationalAlgebra.multiply_congr (congrAp2 RationalScalarPowerGaussianEmbedding.powerF
    (.eqRefl (readAt d x)) (factor Z q C x hm)) (.eqRefl _)

theorem level_ratio (A B A' B' : PTm 2) (C : PTm 3) (q Z : PTm 1)
    (hm : Γ ⊢[PRAAx] le two m)
    (s : Γ ⊢[PRAAx] commuting S d m x) (t : Γ ⊢[PRAAx] commuting T e m y)
    (h : Γ ⊢[PRAAx] nonzero (determinant (readAt H x) (readAt d x)))
    (g : Γ ⊢[PRAAx] nonzero (determinant (readAt G y) (readAt e y)))
    (w : Γ ⊢[PRAAx] nonzero (readAt W y))
    (f : Γ ⊢[PRAAx] triangleRegular F m y) (hr : Γ ⊢[PRAAx] nonzero (readAt r y))
    (a : Γ ⊢[PRAAx] regular (detBody T e) m y) :
    Γ ⊢[PRAAx] divide
      ((calibrated S (multiply (corner Z) C) d H A B q).ratio (identityMat (readAt d x)) m x)
      ((calibrated T (multiply (corner W) F) e G A' B' r).ratio (identityMat (readAt e y)) m y) ≐
        divide (levelAmount S C d q Z m x) (levelAmount T F e r W m y) := by
  refine (calibrated_ratio A B A' B' (multiply (corner Z) C) q s t h g
    (corner_regular w f) hr a).eqTrans ?_
  exact RationalDivision.divide_congr (level_amount S C d q Z x hm) (level_amount T F e r W y hm)

#print axioms level_tests
#print axioms level_scalar
#print axioms level_form
#print axioms level_amount
#print axioms level_ratio

end LeanProofs.IPRA.Analysis.RationalPulledMetric
