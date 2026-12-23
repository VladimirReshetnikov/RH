import IPRADerivations.Algebra.FiniteSeries.WordFieldSquare
import IPRADerivations.Algebra.FiniteSeries.TowerMonicSquare

/-! # An inert quadratic root at every positive precision

Work with the same relation and the same residue field at every
precision. Both the root and inverse are explicit Newton terms. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation subst_residueRelation)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p d H δ : PTm n}

def squareAt (p d H S T δ k : PTm n) :=
  let q := pw p k
  liftedWordSquare q d (residueRelation p q d H) S δ (halfUnit p)
    (fieldSquare p d H H T δ) (fieldSquareInv p d H H T δ) k

def squareInvAt (p d H S T δ k : PTm n) :=
  let q := pw p k
  liftedWordSquareInv q d (residueRelation p q d H) S δ (halfUnit p)
    (fieldSquare p d H H T δ) (fieldSquareInv p d H H T δ) k

omit [Coefficients] in
ipra_subst squareAt [subst_liftedWordSquare,subst_residueRelation,subst_halfUnit,
  subst_fieldSquare,subst_fieldSquareInv]
omit [Coefficients] in
ipra_subst squareInvAt [subst_liftedWordSquareInv,subst_residueRelation,subst_halfUnit,
  subst_fieldSquare,subst_fieldSquareInv]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem square_at (S T k : PTm n) (h : Γ ⊢[PRAAx] WordField.valid p d H)
    (hk : Γ ⊢[PRAAx] le one k) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (even : Γ ⊢[PRAAx] dvd two d) (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let q := pw p k
    let R := residueRelation p q d H
    let b := squareAt p d H S T δ k
    let t := squareInvAt p d H S T δ k
    Γ ⊢[PRAAx] coeffScale q d one b ≐ b ⋏ coeffScale q d one t ≐ t ⋏
      coeffMul q d R S b b ≐ coeffNeg q d (coeffScale q d δ (basis q d zero)) ⋏
      coeffMul q d R S b t ≐ coeffUnit q d R S ⋏
      coeffScale p d one b ≐ coeffScale p d one (fieldSquare p d H H T δ) := by
  have seed := field_square T h (.eqRefl H) odd even miss
  exact monic_lifted_square p k d H S T δ _ _ _ (WordField.base h) hk
    (dvd_le_of_pos even (Common.pos_of_one_le h.andE₂.andE₁)) h.andE₂.andE₂.andE₁
    seed.andE₁ seed.andE₂.andE₁ seed.andE₂.andE₂

#print axioms square_at

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
