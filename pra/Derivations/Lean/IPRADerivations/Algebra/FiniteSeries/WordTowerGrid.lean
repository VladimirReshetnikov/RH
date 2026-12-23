import IPRADerivations.Algebra.FiniteSeries.WordTowerFrame
import IPRADerivations.Algebra.FiniteSeries.RationalCyclicGrid
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # A rational Fourier product over the computed monic tower

Use the projection of order one to obtain separation of the lifted
root. The cyclic table computes the product for any period dividing
the residue group order, including composite periods. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open ModularArithmetic (prime_power_inverse)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p k a f N D U V H : PTm n}

theorem tower_root_separated (S : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p a f)
    (hk : Γ ⊢[PRAAx] le one k) (ha : Γ ⊢[PRAAx] le two a) (hD : Γ ⊢[PRAAx] le one D)
    (size : Γ ⊢[PRAAx] lt (succ (D*a)) N)
    (inv :
      let q := pw p k
      let R := towerPacket p k a f N D U
      Γ ⊢[PRAAx] coeffMul q (D*a) R S U V ≐ coeffUnit q (D*a) R S)
    (hH : Γ ⊢[PRAAx] le one H) (div : Γ ⊢[PRAAx] dvd H (WordField.size p a)) :
    let R := towerPacket p k a f N D U
    Γ ⊢[PRAAx] separatedPowers (pw p k) (D*a) R S (towerRoot p k a f N D R S H) H := by
  have big := le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a hD)
  have haN := lt_of_le_of_lt (le_trans big (le_succ_self _)) size
  have root := embed_root_at S zero zero zero h hk (le_trans ha big) (.eqRefl _) size
    ha (one_mul a) (le_refl one) (eq_add_of_le hD).eqSymm ha haN
    (pw_one_le (WordField.pos h) a) inv hH div
  exact root.andE₂.andE₂.andE₂.andE₁

/-- The input Y is rational. Its coefficient of degree i need only be
integral after multiplication by p^i. The row multiplier b is arbitrary. -/
theorem tower_rational_grid (S X d L Q K b w Y : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p a f)
    (hk : Γ ⊢[PRAAx] le one k) (ha : Γ ⊢[PRAAx] le two a) (hD : Γ ⊢[PRAAx] le one D)
    (size : Γ ⊢[PRAAx] lt (succ (D*a)) N)
    (inv :
      let q := pw p k
      let R := towerPacket p k a f N D U
      Γ ⊢[PRAAx] coeffMul q (D*a) R S U V ≐ coeffUnit q (D*a) R S)
    (hH : Γ ⊢[PRAAx] le two H) (div : Γ ⊢[PRAAx] dvd H (WordField.size p a))
    (fit : Γ ⊢[PRAAx] le L (Q*w))
    (hy :
      let r := weightedRoot (pw p k) one one
      let C := coeffUnit (pw p k) H r zero
      Γ ⊢[PRAAx] scaledPrefix p k H r zero C (succ d) Y (scaledRationalSeries p k H r zero C d Y)) :
    let q := pw p k
    let F := D*a
    let R := towerPacket p k a f N D U
    let Z := towerRoot p k a f N D R S H
    let M := copyMatrix q F Q H w (fourierTable q F R S Q H Z K b)
    Γ ⊢[PRAAx] scaledWords p k F R S X d L (rationalCyclicGrid H d L Q K b w Y)
      (matrixProduct q F R S d L (w*H) M (scaledRationalSeries p k F R S X d Y)) := by
  intro q F R Z M
  have hp := prime_of_test h.andE₁
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hF := le_trans (le_trans Common.one_le_two ha)
    (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a hD))
  have sep := tower_root_separated S h hk ha hD size inv (le_trans Common.one_le_two hH) div
  have away : Γ ⊢[PRAAx] neg (dvd p H) :=
    .impI (succ_ne_zero ((period_inverse h div).wk.eqSymm.eqTrans (dvd_mul_all _ .hyp0)))
  have unit := (rem_of_eq (mul_comm H _)).eqTrans (prime_power_inverse p k H hp hk away)
  let : UnitReduction := ⟨MonicCoefficients.monic_unit_action⟩
  exact rational_cyclic_grid p k F R S Z X d L Q H K b w Y _ hp hq hF
    (generator_relation_lt q F _ (le_trans Common.one_le_two hq)) hH fit sep unit hy

#print axioms tower_root_separated
#print axioms tower_rational_grid

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
