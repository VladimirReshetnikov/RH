import IPRADerivations.Algebra.FiniteAlgebra.ExactDigitQuotient
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjectionScale
import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # Calibrating a quotient from two cleared packets

An identity pʲ A = pʲ⁺¹ B modulo pᵏ gives an exact digit quotient
for A and identifies its reduction with B when j + 1 < k.
The first cancellation needs all D coordinates, even when the final
projection only reads the first I. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open Primes (prime)
open ModularArithmetic (scalarVector subst_scalarVector scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_power_quotient (p k D I j A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (room : Γ ⊢[PRAAx] lt (succ j) k)
    (hI : Γ ⊢[PRAAx] le I D) (div : Γ ⊢[PRAAx] dvd p (pw p k))
    (eq : let q := pw p k
      Γ ⊢[PRAAx] scalarVector q D (pw p j) A ≐ scalarVector q D (pw p (succ j)) B) :
    let q := pw p k
    let Ω := quotientVector p D A
    Γ ⊢[PRAAx] scalarVector q D p Ω ≐ scalarVector q D one A ⋏
      scalarVector p I one Ω ≐ scalarVector p I one B := by
  let q := pw p k
  have pos := le_trans Common.one_le_two hp.andE₁
  have hq := pw_one_le pos k
  have first := WeightedMangoldt.pw_lt_exp hp.andE₁ (le_of_lt room)
  have last := WeightedMangoldt.pw_lt_exp hp.andE₁ room
  have raised (X : PTm n) : Γ ⊢[PRAAx] scalarVector q D (pw p j) (scalarVector q D p X) ≐
      scalarVector q D (pw p (succ j)) X := by
    refine (scalar_vector_multiply _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [pw_succ] using [subst_scalarVector]
  have proj := packet_scalar_cancel p k D D (pw p j) A _ hp (pw_one_le pos _) first (le_refl D)
    (eq.eqTrans (raised B).eqSymm)
  have z := proj.eqTrans ((project_scale _ _ _ _ _ _ pos hq div (le_refl _)).eqTrans
    (scalar_vector_dvd _ _ _ _ pos (dvd_self' (Common.pos_of_one_le pos))))
  have quot := exact_digit_quotient q p D A pos z
  refine .andI quot (packet_scalar_cancel _ _ _ _ _ _ _ hp (pw_one_le pos _) last hI ?_)
  refine (raised _).eqSymm.eqTrans ?_
  ipra_rw [quot] using [subst_scalarVector]
  refine (scalar_vector_multiply _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ eq)
  ipra_rw [Common.mul_one_right] using [subst_scalarVector]

#print axioms packet_power_quotient

end LeanProofs.IPRA.Algebra.FiniteAlgebra
