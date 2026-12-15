import IPRADerivations.Algebra.FiniteSeries.RationalCyclicGrid
import IPRADerivations.Algebra.FiniteSeries.OrbitSeed
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales
import IPRADerivations.Foundations.NumeralParity

/-! # A rational Fourier table of period p² − 1

The prime determines the external list of differences. Keep the
period expression in all of the matrix dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_square_of_pos)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_mul num_le num_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
theorem inert_degree_num {p : ℕ} (hp : 1 ≤ p) :
    Γ ⊢[PRAAx] inertDegree (num p : PTm n) ≐ num (p*p-1) := by
  have e := (inert_square_of_pos (num p) (num_le (Γ := Γ) hp)).eqTrans (num_mul p p)
  have s : p*p-1+1 = p*p := Nat.sub_add_cancel (Nat.mul_pos hp hp)
  exact succ_inj (e.eqTrans (show Γ ⊢[PRAAx] (num (p*p) : PTm n) ≐ num (p*p-1+1) by rw [s]; exact .eqRefl _))

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  [PackedMonicCoefficients] [UnitReduction]

theorem inert_cyclic_grid {p₀ : ℕ} (hp : p₀.Prime) (k F R S Z X d L t K a w Y : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num p₀) k) F)) (fit : Γ ⊢[PRAAx] le L (t*w)) :
    let p := (num p₀ : PTm n)
    let q := pw p k
    let m := inertDegree p
    let r := weightedRoot q one one
    let U := coeffUnit q m r zero
    let V := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let B := matrixProduct q F R S d L (w*m) V (scaledRationalSeries p k F R S X d Y)
    (Γ ⊢[PRAAx] orbitSeed p k F R S Z m) →
    (Γ ⊢[PRAAx] scaledPrefix p k m r zero U (succ d) Y (scaledRationalSeries p k m r zero U d Y)) →
    (Γ ⊢[PRAAx] scaledWords p k F R S X d L (rationalCyclicGrid (p₀*p₀-1) m d L t K a w Y) B) := by
  intro p q m r U V B orbit hy
  have prime := num_prime (Γ := Γ) hp
  have size : 2 ≤ p₀*p₀-1 := by
    have := Nat.mul_le_mul hp.two_le hp.two_le
    omega
  have inv := (congrAp2 remF (mul_comm m _) (.eqRefl _)).eqTrans orbit.andE₂.andE₂
  exact rational_cyclic_grid p k F R S Z X d L t m K a w Y _ size prime
    (le_trans prime.andE₁ (le_base_pw hk)) hF hR (inert_degree_num hp.pos) fit orbit.andE₂.andE₁ inv hy

#print axioms inert_degree_num
#print axioms inert_cyclic_grid

end LeanProofs.IPRA.Algebra.FiniteSeries
