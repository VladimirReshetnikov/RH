import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedThetaMap
import IPRADerivations.Algebra.DividedPowers.DescendedSepticFactor

/-! # The ramified theta data from the descended degree-seven map

The new marked point permits a signed speed −ρ and a quadratic
correction in the original packet. The same four coefficient
tables supply the derivative factor and the polynomial identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open RationalMap
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_descended_data (c : TableContext Γ) (ρ a α A B C P : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (sq : constantTable c ρ ^ 2 = -7)
    (speed : constantTable c α = -constantTable c ρ)
    (curve : 2 * constantTable c a ^ 2 = 15 - 3 * constantTable c ρ)
    (iA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (iB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (iP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (rows :
      let w := constantTable c (halfComplement c.q c.F c.R c.S ρ)
      (∀ j, j ≤ 12 → TableRing.rowValue c A j = descendedRowA w j) ∧
      (∀ j, j ≤ 12 → TableRing.rowValue c B j = descendedRowB w j) ∧
      (∀ j, j ≤ 12 → TableRing.rowValue c C j = descendedRowC w j) ∧
      (∀ j, j ≤ 3 → TableRing.rowValue c P j = descendedRowP w j)) :
    let H := septicWeight c.q c.F c.R c.S ρ
    let h := coeffMul c.q c.F c.R c.S ρ H
    RamifiedThetaData c a (num 7) ρ α one P (ramifiedThetaConstant c.q c.F h) H := by
  intro H h
  let w := constantTable c (halfComplement c.q c.F c.R c.S ρ)
  obtain ⟨hA,hB,hC,hP⟩ := rows
  obtain ⟨rel,sign,corr⟩ := descended_scalar_equations c ρ odd sq
  have he : constantTable c (ramifiedThetaConstant c.q c.F h) =
      -(4 * constantTable c ρ * constantTable c H) := by
    refine (of_table_const_neg c _).trans ?_
    change -constantTable c (coeffScale c.q c.F two (coeffScale c.q c.F two h)) = _
    unfold h
    rw [constant_table_two,constant_table_two,constant_table_mul]
    ring
  refine ⟨iP, ?_, ⟨-1, ?_⟩, he, ?_, ?_⟩
  · rw [speed,neg_sq,sq,table_scalar_num]
    norm_num
  · rw [speed]
    ring
  · refine descended_theta_test c a (coeffZero c.q c.F) α A B C P w _ rel
      (descended_scalar_curve c ρ a odd curve) (speed.trans sign.symm) ?_ iA iB hA hB hC hP
    change 14 * constantTable c (coeffZero c.q c.F) + constantTable c _ = _
    rw [constant_table_zero,he,corr]
    ring
  · exact descended_derivative_factor c _ P ρ w rel sign hP

#print axioms ramified_descended_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
