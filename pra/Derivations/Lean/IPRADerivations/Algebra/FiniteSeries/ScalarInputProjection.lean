import IPRADerivations.Algebra.FiniteSeries.ScalarResidueInput
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # Read the leading projected row from the scalar input

For arbitrary precision above the series degree the top power
of p cancels after projecting to any prefix of length L, including
the full vector. The support progression has independent period I. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem projection_of_scalar_input_at (p k d D I L R S T g B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (room : Γ ⊢[PRAAx] lt d k) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] le L D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (width : Γ ⊢[PRAAx] le two I)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScalar (pw p k) D R S p)
    (div : Γ ⊢[PRAAx] jetDivisible (pw p k) D p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p k) D (succ d) I one T)
    (eq : let q := pw p k
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) (coeffScalar q D R S p) T ≐ evalJet q D R S d (succ d) T g)
    (test : Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ scalarInputTest p k D (succ I) T B) :
    Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ scalarVector p L one (entry g (succ I)) ≐ scalarVector p L one B := by
  let q := pw p k
  have hk := lt_of_le_of_lt (zero_le _) room
  have small := WeightedMangoldt.pw_lt_exp hp.andE₁ (Common.pred_lt (Common.pos_of_one_le hk))
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (pred k)
  refine .impI ?_
  have hm : lt (succ I) (succ d) :: Γ ⊢[PRAAx] lt (succ I) (succ d) := .hyp0
  have prec := lt_of_le_of_lt (Common.le_of_lt_succ hm) room.wk
  have row := scalar_coefficient_test p k D R S d I T g B hp.andE₁.wk hq.wk hD.wk hR.wk hd.wk width.wk
    low.wk tan.wk div.wk supp.wk eq.wk (fun A => MonicCoefficients.monic_unit_action q D R S A hq.wk hD.wk hR.wk)
    hm prec (test.wk.impE hm)
  dsimp only at row
  rw [coordinate_scale, coordinate_scale] at row
  exact FiniteAlgebra.packet_scalar_cancel p k D L (pw p (pred k)) _ _ hp.wk pos.wk small.wk hi.wk row

theorem projection_of_scalar_input (p k d D I R S T g B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (room : Γ ⊢[PRAAx] lt d k) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hi : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (width : Γ ⊢[PRAAx] le two I)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScalar (pw p k) D R S p)
    (div : Γ ⊢[PRAAx] jetDivisible (pw p k) D p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p k) D (succ d) I one T)
    (eq : let q := pw p k
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) (coeffScalar q D R S p) T ≐ evalJet q D R S d (succ d) T g)
    (test : Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ scalarInputTest p k D (succ I) T B) :
    Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ scalarVector p I one (entry g (succ I)) ≐ scalarVector p I one B :=
  projection_of_scalar_input_at p k d D I I R S T g B hp hd room hq
    (le_trans Common.one_le_two (le_trans width hi)) hi hR width low tan div supp eq test

#print axioms projection_of_scalar_input_at
#print axioms projection_of_scalar_input

end LeanProofs.IPRA.Algebra.FiniteSeries
