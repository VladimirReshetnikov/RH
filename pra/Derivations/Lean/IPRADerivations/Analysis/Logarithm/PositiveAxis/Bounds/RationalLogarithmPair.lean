import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalPrice
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalSignedBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Logarithmic rates of normalized fractions and repeated pairs

The logarithm is taken on the absolute value of each scalar. Its
upper bound is signed, so repeated factors below one keep their credit. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bounded_power bounded_product)
open RationalArithmetic (represents)
open RationalEnergyComparison (absolute_cross)
open RationalGaussianEmbedding (embed embed_multiply exact_bound)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (denominator_positive)
open RationalPolynomialDiagonal (amount amount_nonzero)
open RationalRepresentations (represents_self)
open RationalScalarPowerGaussianEmbedding (power_embedding)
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

private theorem cap (x k : PTm n) :
    Γ ⊢[PRAAx] bounded (embed (RationalScalarPowerGaussianEmbedding.power x k))
      (pw (zabs (numeratorOf x)) k) (pw (denominatorOf x) k) := by
  have e := power_embedding (Γ := Γ) x k
  unfold RationalScalarPowerGaussianEmbedding.law at e
  ipra_rw [e] using [subst_bounded]
  have d := denominator_positive (Γ := Γ) x
  exact bounded_power _ _ _ _ d (exact_bound d (represents_self x))

theorem under_amount (k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (hy : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D b) :
    let q := amount x y k
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D
      (ZT.ofNat k*a + ZT.ofNat k*b) := by
  have p := power k hd hx
  have r := power k hd hy
  refine rational_under _ _ _ D _ (amount_nonzero k hx.andE₁.andE₁ hy.andE₁.andE₁) ?_
    (product hd p r)
  unfold amount
  ipra_rw [embed_multiply] using [subst_bounded]
  exact bounded_product _ _ _ _ _ _ p.andE₁.andE₂ r.andE₁.andE₂ (cap x k) (cap y k)

theorem under_amount_pair (k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a) :
    let q := amount x x k
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat (two*k)*a) := by
  refine under_congr hd (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_ (under_amount k hd h h)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat]
  ipra_simps
  ring

#print axioms under_represents
#print axioms under_normalize
#print axioms under_amount
#print axioms under_amount_pair

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
