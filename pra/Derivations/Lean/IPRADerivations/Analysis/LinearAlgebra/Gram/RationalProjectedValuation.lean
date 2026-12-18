import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedColumns
import IPRADerivations.Core.LinearCombination

/-! # Finite valuation tests for a Gram determinant

The valuation of the nonzero test product controls the Gram determinant
up to the cost of the projected pairing. For integral input columns and
dual rows, it suffices to clear the projection on the input subspace. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalArithmetic (multiply subst_multiply)
open RationalLocalClearing (clearCost cost_integral_left restrictionCost cost_of_columns det_floor)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V X Y m k F B d : PTm n}

def testProduct (H V X Y m k : PTm n) :=
  multiply (determinant (pairing H X V m k) k) (determinant (pairing H V Y m k) k)

ipra_subst testProduct [subst_multiply,subst_determinant,subst_pairing]

theorem projected_cost (V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (wd : Γ ⊢[PRAAx] le d m)
    (eq : Γ ⊢[PRAAx] matEq (matMul F B m d k) Y m k)
    (hx : Γ ⊢[PRAAx] integralRect p (matMul (transpose X m k) H k m m) k m)
    (hy : Γ ⊢[PRAAx] integralRect p Y m k) :
    Γ ⊢[PRAAx] le (clearCost p (projected H V X Y m k) k k)
      (restrictionCost p (metricProjector H V m k) F m m d) :=
  le_trans (cost_integral_left p _ _ k m k hp hx)
    (cost_of_columns (metricProjector H V m k) m hp wd eq hy)

variable (hp : Γ ⊢[PRAAx] prime p)
  (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
  (t : Γ ⊢[PRAAx] nonzero (testProduct H V X Y m k))

include hp h t

theorem value_projected :
    let z := determinant (projected H V X Y m k) k
    Γ ⊢[PRAAx] nonzero z ⋏
      ZT.eq (value p (determinant (metricGram H V m k) k) + value p z)
        (value p (testProduct H V X Y m k)) := by
  have a := congr_value p _ _ hp t (determinant_projected X Y h)
  have b := ((nonzero_multiply_iff _ _).iffMp a.andE₁).andE₂
  have c := value_multiply p _ _ hp h b
  refine .andI b ?_
  ipra_lc ZT.toZ_eq a.andE₂ - ZT.toZ_eq c.andE₂

theorem gram_le_of_projected {β : ZT n}
    (low : Γ ⊢[PRAAx] zle (-β) (value p (determinant (projected H V X Y m k) k))) :
    Γ ⊢[PRAAx] zle (value p (determinant (metricGram H V m k) k))
      (value p (testProduct H V X Y m k) + β) := by
  have v := value_projected hp h t
  ipra_zle zsl low with -ZT.toZ_eq v.andE₂

theorem gram_le_of_cost :
    Γ ⊢[PRAAx] zle (value p (determinant (metricGram H V m k) k))
      (value p (testProduct H V X Y m k) + ZT.ofNat (clearCost p (projected H V X Y m k) k k)) :=
  gram_le_of_projected hp h t (det_floor hp (value_projected hp h t).andE₁)

theorem gram_le_of_restriction (wd : Γ ⊢[PRAAx] le d m)
    (eq : Γ ⊢[PRAAx] matEq (matMul F B m d k) Y m k)
    (hx : Γ ⊢[PRAAx] integralRect p (matMul (transpose X m k) H k m m) k m)
    (hy : Γ ⊢[PRAAx] integralRect p Y m k) :
    Γ ⊢[PRAAx] zle (value p (determinant (metricGram H V m k) k))
      (value p (testProduct H V X Y m k) +
        ZT.ofNat (restrictionCost p (metricProjector H V m k) F m m d)) := by
  have a := gram_le_of_cost hp h t
  have b := projected_cost V hp wd eq hx hy
  ipra_zle zsl a + sl b

#print axioms projected_cost
#print axioms value_projected
#print axioms gram_le_of_projected
#print axioms gram_le_of_cost
#print axioms gram_le_of_restriction

end LeanProofs.IPRA.Analysis.RationalMetricPairing
