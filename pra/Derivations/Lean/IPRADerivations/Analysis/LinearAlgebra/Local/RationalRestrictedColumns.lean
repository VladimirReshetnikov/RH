import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedClearing

/-! # Clearing a map on arbitrary integral inputs from a subspace

An input Y in the span of F has coordinates QY in the integral
spanning family S obtained from local Smith reduction. The cost
of applying P to Y is therefore bounded by the cost of P S. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalLattice (rowBasis rowBasisCoord rowBasisSpan
  rowBasisCoord_integral rowBasis_span_eq)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F Y B b d k : PTm n}

theorem span_coordinates (hp : Γ ⊢[PRAAx] prime p) (wd : Γ ⊢[PRAAx] le d b)
    (eq : Γ ⊢[PRAAx] matEq (matMul F B b d k) Y b k) :
    Γ ⊢[PRAAx] matEq Y (matMul (rowBasisSpan p F b d)
      (matMul (rowBasisCoord p F b d) Y d b k) b d k) b k := by
  let S := rowBasisSpan p F b d
  let Q := rowBasisCoord p F b d
  have e := matEq_trans (matEq_symm eq)
    (matMul_congr_left B b d k (rowBasis_span_eq p F b d hp wd))
  have g := matEq_trans (matMul_assoc Q F B d b d k) (matMul_congr_right Q d b k eq)
  exact matEq_trans e (matEq_trans (matMul_assoc S (rowBasis p F b d) B b d d k)
    (matMul_congr_right S b d k g))

theorem cost_of_columns (P m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wd : Γ ⊢[PRAAx] le d b)
    (eq : Γ ⊢[PRAAx] matEq (matMul F B b d k) Y b k)
    (hy : Γ ⊢[PRAAx] integralRect p Y b k) :
    Γ ⊢[PRAAx] le (clearCost p (matMul P Y m b k) m k) (restrictionCost p P F m b d) := by
  let S := rowBasisSpan p F b d
  let Z := matMul (rowBasisCoord p F b d) Y d b k
  have e := matEq_trans (matMul_congr_right P m b k (span_coordinates hp wd eq))
    (matEq_symm (matMul_assoc P S Z m b d k))
  have int := integralRect_matMul p _ Y d b k hp (rowBasisCoord_integral p F b d hp wd) hy
  exact le_congr (clearCost_congr_matEq p _ _ _ _ hp e).eqSymm (.eqRefl _)
    (cost_integral_right p (matMul P S m b d) Z m d k hp int)

#print axioms span_coordinates
#print axioms cost_of_columns

end LeanProofs.IPRA.Analysis.RationalLocalClearing
