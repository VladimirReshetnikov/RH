import IPRADerivations.Algebra.FiniteSeries.StandardOppositeWords
import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerProjection

/-! # Computing a signed evaluation basis at a prime power

Use the full order of −p and representatives for the action of p².
This determines one matrix at each precision from the two lifted
roots, with the inverse reducing to the inverse over the residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation subst_residueRelation)
open LeanProofs.IPRA.Algebra.FiniteFields (scalarRoot)
open LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
  (matrix matrixOver subst_matrixOver opposite_orbit monic_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open ModularArithmetic.PackedRectangle
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open OppositeOrder (order subst_order)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D δ j k : PTm n}

def oppositeMatrix (f : PTm 2) (p D δ k x : PTm n) :=
  let d := order p D
  let H := firstMonicIrreducibleWord p d
  let q := pw p k
  matrixOver f p q d (residueRelation p q d H) (oppositeRootWord p D k)
    (oppositeSquareWord p D δ k) D x

ipra_subst oppositeMatrix [subst_matrixOver,subst_order,subst_firstMonicIrreducibleWord,
  subst_residueRelation,subst_oppositeRootWord,subst_oppositeSquareWord,pw]

theorem opposite_basis (f : PTm 2) (x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let q := pw p k
    let d := order p D
    let H := firstMonicIrreducibleWord p d
    let z := WordField.orderRoot p d H D
    let b := scalarRoot p d H (rem (pred p * δ) p)
    let N := two * phi D
    let M := matrix f p d H z b D x
    let U := oppositeMatrix f p D δ k x
    let V := frameInverse q N N U
    Γ ⊢[PRAAx] basisChange q N U V ⋏ changeBase q p N N U ≐ M ⋏
      changeBase q p N N V ≐ frameInverse p N N M := by
  intro q d H z b N M U V
  have h := opposite_orbit f x hp hD nd small large miss
  have Z := opposite_root_word hp hk hD nd small large
  have B := opposite_square_word hp hk hD nd small large miss
  exact monic_basis h.andE₁ h.andE₂ hk Z.andE₁ B.andE₁ Z.andE₂.andE₁ B.andE₂.andE₁

#print axioms opposite_basis

end LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
