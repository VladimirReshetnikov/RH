import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainVolume
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalClearedProducts

/-! # Volumes from a cleared lift triangle

Recover the volume on the full space or on an invariant subspace
by applying the determinant exchange law and dividing by the starting
Gram determinant. The same four products of the square coefficients
work for both dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalLiftChainExchange (LiftTriangle LiftTriangleValid nodeGram nodeBasis
  nonzero_ratProd triLam triAlpha triKappa triMu determinant_lift_chain_exchange
  determinant_good_subspace_lift_chain_exchange)
open RationalLiftChainExchange renaming inst1 → dimAt
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular)
open RationalScaledProducts (cleared_product)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T : LiftTriangle}
  {A D R : PTm 2} {d : PTm 1} {c q m x E : PTm n}

def clearing (T : LiftTriangle) (m x : PTm n) :=
  multiply (triAlpha T zero m x) (triMu T zero m x)

def coefficient (T : LiftTriangle) (m x : PTm n) :=
  multiply (triLam T zero m x) (triKappa T zero m x)

def squareFactors (T : LiftTriangle) (c q m x : PTm n) :=
  nonzero (clearing T m x) ⋏
    rationalEq (coefficient T m x) (multiply (clearing T m x) (multiply c (power q m)))

def invariant (T : LiftTriangle) (R : PTm 2) (d : PTm 1) (E m x : PTm n) :=
  let D := T.d₀At (Syn.shift x)
  let k := dimAt d (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    matEq (matMul (T.SAt (var 0) (Syn.shift x)) (Syn.shift E) D D k)
      (matMul (Syn.shift E) (inst2 R (var 0) (Syn.shift x)) D k k) D k)

def start (T : LiftTriangle) (E k x : PTm n) :=
  determinant (metricGram (T.G₀At x) E (T.d₀At x) k) k

def finish (T : LiftTriangle) (E k m x : PTm n) :=
  let N := T.dimAt zero m x
  let V := matMul (nodeBasis T zero m x) E N (T.d₀At x) k
  determinant (metricGram (T.GAt zero m x) V N k) k

def restricted (T : LiftTriangle) (E k m x : PTm n) :=
  divide (finish T E k m x) (start T E k x)

variable (ht : Γ ⊢[PRAAx] LiftTriangleValid T m x)
  (ha : Γ ⊢[PRAAx] regular A m x)
  (hs : Γ ⊢[PRAAx] squareFactors T c q m x)

include ht ha hs

theorem triangle (hb : Γ ⊢[PRAAx] nonzero (determinant (T.G₀At x) (T.d₀At x)))
    (hd : Γ ⊢[PRAAx] individual A T.S D T.d₀ q m x) :
    let k := T.d₀At x
    Γ ⊢[PRAAx] rationalEq (divide (determinant (nodeGram T zero m x) k)
      (determinant (T.G₀At x) k)) (volume A D c k m x) :=
  cleared_product hs.andE₁ hb (nonzero_ratProd A m x ha) hs.andE₂ hd
    (determinant_lift_chain_exchange T m x ht)

theorem restricted_triangle (hb : Γ ⊢[PRAAx] nonzero (start T E (dimAt d x) x))
    (hi : Γ ⊢[PRAAx] invariant T R d E m x)
    (hd : Γ ⊢[PRAAx] individual A R D d q m x) :
    let k := dimAt d x
    Γ ⊢[PRAAx] rationalEq (restricted T E k m x) (volume A D c k m x) :=
  cleared_product hs.andE₁ hb (nonzero_ratProd A m x ha) hs.andE₂ hd
    (determinant_good_subspace_lift_chain_exchange T m x E R d ht hi)

#print axioms triangle
#print axioms restricted_triangle

end LeanProofs.IPRA.Analysis.RationalChainVolume
