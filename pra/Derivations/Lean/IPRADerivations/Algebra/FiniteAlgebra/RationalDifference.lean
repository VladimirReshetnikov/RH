import IPRADerivations.Algebra.FiniteAlgebra.RationalLinear
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NegativeAgreement

/-! # Subtract rational coordinate vectors without changing the clearing factor -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector)
open LeanProofs.IPRA.Analysis
open RationalPrimeDivisibility
open RationalArithmetic (multiply negative subst_negative)
open RationalAlgebra (multiply_negative negative_congr)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalDifference (m X Y : PTm n) :=
  rationalAdd m X (rationalScale m (negative (natCode one)) Y)
ipra_subst rationalDifference [subst_rationalAdd,subst_rationalScale,subst_negative,subst_natCode]

theorem cleared_difference (p k c m X Y A B : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] clearedTable p k c m X A) (hy : Γ ⊢[PRAAx] clearedTable p k c m Y B) :
    let q := pw p k
    Γ ⊢[PRAAx] clearedTable p k c m (rationalDifference m X Y)
      (sumVector q m A (scalarVector q m (pred q) B)) := by
  intro q
  have minus : Γ ⊢[PRAAx] agreesAt p k (multiply (natCode one) (negative (natCode one)))
      (natCode (pred q)) := by
    have unit := (natCode_multiply (Γ := Γ) one one).eqTrans (natCode_congr (one_mul _))
    refine agree_congr ((multiply_negative _ _).eqTrans (negative_congr unit)).eqSymm
      (natCode_congr (Common.mul_one_right _)) (negative_natural p k one hp)
  have sub := cleared_scale p k one c m _ Y _ B hp minus hy
  ipra_rw [one_mul] at sub using [subst_clearedTable]
  exact cleared_add p k c m X _ A _ hp hx sub

#print axioms cleared_difference

end LeanProofs.IPRA.Algebra.FiniteAlgebra
