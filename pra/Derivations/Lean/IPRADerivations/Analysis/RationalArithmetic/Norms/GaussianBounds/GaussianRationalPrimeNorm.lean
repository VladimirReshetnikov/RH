import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots

/-! The squared norm of a Gaussian rational uses the same cleared
sum of two squares and squared denominator at every prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPrimeNorm

open_ipra
open GaussianRationalMetric (qnormSq qnormSq_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalHorner (canonical qzero)
open ComplexLogarithmRemainder (re im normSq_eval)
open RationalPrimeValuation (value nonzero value_of_representation)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_sq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the signed valuation from the integral numerator and denominator.
The numerator rule gets the cleared coordinates and the positivity of their norm. -/
theorem of_components (p q : PTm n) (u : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] canonical q)
    (hn : Γ ⊢[PRAAx] neg (q ≐ qzero))
    (hnum :
      let z := rawGaussian q
      let a := zabs (re z)
      let b := zabs (im z)
      let t := normNumerator q
      (Γ ⊢[PRAAx] a*a+b*b ≐ t) → (Γ ⊢[PRAAx] t ≐ succ (pred t)) →
        (Γ ⊢[PRAAx] val p t ≐ u.pos))
    (hden : Γ ⊢[PRAAx] val p (rawDen q) + val p (rawDen q) ≐ u.neg) :
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value p (qnormSq q)) u := by
  let z := rawGaussian q
  let D := rawDen q
  let t := normNumerator q
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive q
  have ht := GaussianRationalFiniteRoots.norm_positive_of_nonzero q hc hn
  have eq : Γ ⊢[PRAAx] zabs (re z)*zabs (re z)+zabs (im z)*zabs (im z) ≐ t := by
    apply deriveNat
    rw [Q.mk_add,map_add,zabs_sq,zabs_sq]
    simpa only [pow_two,t,z,normNumerator] using (normSq_eval (Γ := Γ) z).symm
  have base := value_of_representation p (qnormSq q) (D*D) (ZT.ofNat t) hp
    (le_congr (.eqRefl _) (zabs_ofNat t).eqSymm ht)
    (RationalAlgebra.positive_product hD hD) (qnormSq_represents q z D hD (raw_represents q))
  have num := (val_congr p (zabs_ofNat t)).eqTrans (hnum eq (Common.pos_of_one_le ht))
  have den := (val_mul hp (Common.pos_of_one_le hD) (Common.pos_of_one_le hD)).eqTrans hden
  exact .andI base.andE₁ (ZT.eq_trans base.andE₂ (ZT.eq_of_parts num den))

#print axioms of_components

end LeanProofs.IPRA.Analysis.GaussianRationalPrimeNorm
