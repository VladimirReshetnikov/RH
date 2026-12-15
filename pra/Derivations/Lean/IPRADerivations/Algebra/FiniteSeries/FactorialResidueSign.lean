import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjectionScale
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction
import IPRADerivations.DiophantineNumberTheory.WilsonConverse

/-! # Cancel the clearing power and the factorial at index p−1

The source precision only needs to exceed the index. Wilson's
congruence supplies the sign after projection to any shorter width. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic (base_divides_power)
open Primes (prime)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.WilsonConverse (wilson_prime)
open Coefficients CoordinateCoefficients

variable [Coefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem factorial_residue_sign (p k D J i X Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] lt i k)
    (hJ : Γ ⊢[PRAAx] le J D) (row : Γ ⊢[PRAAx] i ≐ pred p)
    (raw : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q D (pw p i) (coeffScale q D (fact i) X) ≐
        coeffScale q D (pw p i) Z) :
    Γ ⊢[PRAAx] coeffScale p J (pred p) X ≐ coeffScale p J one Z := by
  let q := pw p k
  have pos := le_trans Common.one_le_two hp.andE₁
  have hq := pw_one_le pos k
  have div := base_divides_power p k hp.andE₁ (lt_of_le_of_lt (zero_le _) hk)
  dsimp only at raw
  simp only [coordinate_scale] at raw
  have cancel := FiniteAlgebra.packet_scalar_cancel p k D J (pw p i) _ _ hp (pw_one_le pos i)
    (WeightedMangoldt.pw_lt_exp hp.andE₁ hk) hJ raw
  have sign : Γ ⊢[PRAAx] rem (fact i) p ≐ rem (pred p) p := by
    have posp := Common.pos_of_two_le hp.andE₁
    refine (congrAp2 remF (congrAp2 factF row (.eqRefl _)) (.eqRefl _)).eqTrans ?_
    exact (wilson_prime hp).eqTrans (Division.div_mod_of_lt posp (Common.pred_lt posp)).andE₂.eqSymm
  rw [coordinate_scale, coordinate_scale]
  refine (ModularArithmetic.scalar_residue_congr _ _ _ _ _ pos sign.eqSymm).eqTrans ?_
  have proj : Γ ⊢[PRAAx] coeffScale p J (fact i) (coeffScale p J one X) ≐ coeffScale p J one Z := by
    simp only [coordinate_scale]
    exact (FiniteAlgebra.project_scale p q D J (fact i) X pos hq div hJ).eqSymm.eqTrans cancel
  simp only [coordinate_scale] at proj
  ipra_rw [ModularArithmetic.scalar_vector_multiply _ _ _ _ _ pos,
    Common.mul_one_right] at proj using [ModularArithmetic.subst_scalarVector]
  exact proj

#print axioms factorial_residue_sign

end LeanProofs.IPRA.Algebra.FiniteSeries
