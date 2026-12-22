import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCappedPower
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalPrice
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalSignedBound

/-! # Logarithmic rates of normalized fractions and repeated pairs

The logarithm is taken on the absolute value of each scalar. Its
upper bound is signed, so repeated factors below one keep their credit. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open RationalArithmetic (represents)
open RationalEnergyComparison (absolute_cross)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (denominator_positive)
open RationalPolynomialDiagonal (amount)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y A B D : PTm n} {a b : ZT n}

theorem under_represents (rep : Γ ⊢[PRAAx] represents x (ZT.ofNat A) B)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a := by
  have eq := (absolute_cross rep).eqTrans (congrMul (.eqRefl _) (zabs_ofNat A))
  have pos := Common.one_le_mul _ _ (denominator_positive (Γ := Γ) x) h.andE₁.andE₁
  have nz := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl one) eq.eqSymm pos)
  exact under_mono (.andI nz (denominator_positive x)) h
    (le_congr (mul_comm _ _) eq (le_refl _))

theorem under_normalize (h : Γ ⊢[PRAAx] under A B D a) :
    let q := normalize (ZT.ofNat A) B
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a :=
  under_represents (normalize_preserves_value _ _ h.andE₁.andE₂) h

theorem under_amount (k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (hy : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D b) :
    let q := amount x y k
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D
      (ZT.ofNat k*a + ZT.ofNat k*b) :=
  under_multiply hd (under_scalar_power k hd hx) (under_scalar_power k hd hy)

theorem under_amount_pair (k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a) :
    let q := amount x x k
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat (two*k)*a) :=
  under_weaken hd (under_amount k hd h h) (by unfold two; ipra_zle 0)

#print axioms under_represents
#print axioms under_normalize
#print axioms under_amount
#print axioms under_amount_pair

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
