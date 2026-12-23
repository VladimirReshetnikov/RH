import IPRADerivations.Algebra.FiniteSeries.StandardMonic
import IPRADerivations.Algebra.FiniteSeries.OppositeOrderSquareLift

/-! # Computed opposite-order and inert square roots without auxiliary matrices

The same presentation works for a root of unity on its own or a
simultaneous lift with the square root of a negative scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic

open_ipra
open WordPacket
open Coefficients (coeffMul coeffUnit)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthResidueSums (scalarVector)
open OppositeOrder (order subst_order)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D j k : PTm n}

def oppositeRoot (p D k : PTm n) :=
  let d := order p D
  rootAt p d (firstMonicIrreducibleWord p d) zero zero D k

ipra_subst oppositeRoot [subst_rootAt,subst_order,subst_firstMonicIrreducibleWord]

theorem opposite_root (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D) :
    let q := pw p k
    let d := order p D
    let H := firstMonicIrreducibleWord p d
    let z := oppositeRoot p D k
    Γ ⊢[PRAAx] scalarVector q d one z ≐ z ⋏
      separatedPowers q d (residueRelation p q d H) zero z D ⋏
      scalarVector p d one z ≐ scalarVector p d one (fieldRoot p d H H zero D) :=
  opposite_root_at zero zero hp hk hD nd small large

def oppositeSquare (p D δ k : PTm n) :=
  let d := order p D
  squareAt p d (firstMonicIrreducibleWord p d) zero zero δ k

def oppositeSquareInv (p D δ k : PTm n) :=
  let d := order p D
  squareInvAt p d (firstMonicIrreducibleWord p d) zero zero δ k

ipra_subst oppositeSquare [subst_squareAt,subst_order,subst_firstMonicIrreducibleWord]
ipra_subst oppositeSquareInv [subst_squareInvAt,subst_order,subst_firstMonicIrreducibleWord]

theorem opposite_pair {δ : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let q := pw p k
    let d := order p D
    let H := firstMonicIrreducibleWord p d
    let R := residueRelation p q d H
    let z := oppositeRoot p D k
    let b := oppositeSquare p D δ k
    let t := oppositeSquareInv p D δ k
    Γ ⊢[PRAAx] (scalarVector q d one z ≐ z ⋏ separatedPowers q d R zero z D ⋏
      scalarVector p d one z ≐ scalarVector p d one (fieldRoot p d H H zero D)) ⋏
      scalarVector q d one b ≐ b ⋏ scalarVector q d one t ≐ t ⋏
      coeffMul q d R zero b b ≐ coeffNeg q d (scalarVector q d δ (basis q d zero)) ⋏
      coeffMul q d R zero b t ≐ coeffUnit q d R zero ⋏
      scalarVector p d one b ≐ scalarVector p d one (fieldSquare p d H H zero δ) :=
  opposite_pair_at zero zero hp hk hD nd small large miss

#print axioms opposite_root
#print axioms opposite_pair

end LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
