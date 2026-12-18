import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainNormalized
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainTriangle
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangleProduct

/-! # Determine the scalar on the chain from its individual squares

On each square compare λκ to αμ times the proposed entry. The entries
outside the strict triangle play no role. Divide the resulting product
by the common power used in the single-step volumes. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide rationalEq_symm rationalEq_trans rationalEq_multiply_congr)
open RationalLiftChainExchange (LiftTriangle triangleEq triangleRegular triProd triProd_eq
  triProd_mul triProd_regular)
open RationalPrimeValuation (nonzero value_power value_multiply)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T : LiftTriangle} {C : PTm 3} {c q m x : PTm n}

def squares (T : LiftTriangle) (C : PTm 3) (m x : PTm n) :=
  triangleRegular T.alpha m x ⋏ triangleRegular T.mu m x ⋏
    triangleEq (multiply T.lam T.kappa) (multiply (multiply T.alpha T.mu) C) m x

def scalar (C : PTm 3) (q m x : PTm n) := divide (triProd C zero m x) (power q m)

theorem squareFactors_of_squares (h : Γ ⊢[PRAAx] squares T C m x)
    (e : Γ ⊢[PRAAx] rationalEq (triProd C zero m x) (multiply c (power q m))) :
    Γ ⊢[PRAAx] squareFactors T c q m x := by
  unfold squares at h
  ipra_rcases h as ⟨ha,hu,eq⟩
  have nz := (value_multiply two _ _ prime_two (triProd_regular ha) (triProd_regular hu)).andE₁
  refine .andI nz (rationalEq_trans (rationalEq_symm (triProd_mul T.lam T.kappa zero m x)) ?_)
  exact rationalEq_trans (triProd_eq eq)
    (rationalEq_trans (triProd_mul _ _ _ _ _) (rationalEq_multiply_congr
      (triProd_mul T.alpha T.mu zero m x) e))

theorem scalar_of_squares (h : Γ ⊢[PRAAx] squares T C m x)
    (hc : Γ ⊢[PRAAx] triangleRegular C m x) (hq : Γ ⊢[PRAAx] nonzero q) :
    Γ ⊢[PRAAx] nonzero (scalar C q m x) ⋏ squareFactors T (scalar C q m x) q m x := by
  have nz := (value_power two q m prime_two hq).andE₁
  exact .andI (value_divide two _ _ prime_two (triProd_regular hc) nz).andE₁
    (squareFactors_of_squares h (restore_factor _ nz))

#print axioms squareFactors_of_squares
#print axioms scalar_of_squares

end LeanProofs.IPRA.Analysis.RationalChainVolume
