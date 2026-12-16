import IPRADerivations.Algebra.DividedPowers.SepticSquareCorrection
import IPRADerivations.Algebra.FiniteSeries.FourierMatrixProjection
import IPRADerivations.Algebra.FiniteSeries.MatrixGapReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! # One quartic correction for all Fourier matrices

Choose the program before the row count, labels, scale and root.
Order and reduction hold for the same lifted matrix. No separation
condition on the root is needed for these two conclusions. -/

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (septicSquareClass septic_square_conditions_at)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree residueRelation residue_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse base_divides_power)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open TableRing
open Coefficients MonicCoefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_fourier (p : PTm n) (prime : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (action : QuarticAction Γ p) :
    let D := inertDegree p
    let F := two*(two*D)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (d s t : PTm n), (Γ ⊢[PRAAx] le one d) →
      let k := d+d
      let q := pw p k
      let u := pred q * primePowerInverse p k b
      let δ := pred q * num 63
      let T := fourthRelation q p D s u δ
      let a := TableRing.monicFourthRoot p k D s t u δ
      let X := fourthParameter q p D s t u δ
      let U := coeffScale q F u (coeffUnit q F T t)
      let V := coeffScale q F (pred q * b) (coeffUnit q F T t)
      let r := residueRelation q p F T
      let H := curveHistory q F T t a (coeffZero q F) d
      let C := coeffScale p F one (inst2 readX (pred p) H)
      ∃ β z g x : PTm n,
        let h := quadraticWeight q F p β
        (Γ ⊢[PRAAx] coeffPower q F T t X D ≐ coeffScale q F p U ⋏
          coeffMul q F T t U V ≐ coeffUnit q F T t ⋏
          (septicWeightEquation p k F T t a h ⋏ coeffScale q F one h ≐ h) ⋏
          squareIntegralTwist p k F T t d z g (curveSeries p k F T t X d a h) ⋏
          correctionOrder logProgram q F x ⋏
          slopeRows logProgram p k F T t X d a h (pred (pw p two)) x ⋏
          projectedTable logProgram p F d x (inertSeries p F r zero d C (coeffUnit p F r zero))) ∧
        ∀ (Z J Q w K c B : PTm n), (Γ ⊢[PRAAx] lt d (pw p B)) →
          let L := Q*w
          let P := copyMatrix q F Q J w (fourierTable q F T t Q J Z K c)
          let y := inst2 projectBody Z (pairT p F)
          let M := copyMatrix p F Q J w (fourierTable p F r zero Q J y K c)
          let arg := tripleData q F T t d L P x
          Γ ⊢[PRAAx] wordOrders (matrixTaylorBody logProgram) q F d L (wordBlock d L * two) (w*J) arg ⋏
            extendedRows projectBody (matrixTaylorBody logProgram) p F r zero d L (positiveGaps two B)
              (inertTable p F r zero B C (coeffUnit p F r zero)) B M (w*J) (pairT p F) arg := by
  intro D F
  obtain ⟨b, hb, cor⟩ := septic_square_correction p prime residue action
  refine ⟨b, hb, ?_⟩
  intro d s t hd k q u δ T a X U V r H C
  obtain ⟨β, z, g, x, tests⟩ := cor d s t hd
  refine ⟨β, z, g, x, tests, ?_⟩
  intro Z J Q w K c B cut L P y M arg
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have div := base_divides_power p k prime.andE₁ hk
  have coeff := tests.andE₂.andE₂.andE₂.andE₂
  have mat := full_fourier_copies q p F T t zero Z J Q w K c hq prime.andE₁ div hF ht
  exact .andI (matrix_taylor_orders logProgram q F T t d L P x (w*J) coeff.andE₁)
    (full_rows logProgram q p F T t zero d L P M (w*J) x C _ B hq prime div hF ht
      cut mat coeff.andE₂.andE₂)

#print axioms septic_square_fourier

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
