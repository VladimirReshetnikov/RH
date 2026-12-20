import IPRADerivations.AnalyticNumberTheory.Zeta.OneSidedEulerLine

/-!
# The principal Euler tails for the one-sided contour
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalEulerTail

open Complex DirichletCharacter MeasureTheory Set
open OneSidedEulerLine (continuousOn_negLogDeriv actual_euler_tail_le split_horizontal_with_euler_tails)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLocalMajorant (phi)
open scoped Interval

/-- The principal log derivative is continuous on the Euler half-plane. -/
theorem continuousOn_principal_negLogDeriv (q : ℕ) [NeZero q] :
    ContinuousOn (fun z => -deriv (LFunctionTrivChar q) z / LFunctionTrivChar q z)
      {z : ℂ | 1 < z.re} :=
  continuousOn_negLogDeriv (1 : DirichletCharacter ℂ q)

theorem principal_euler_tail_le (q : ℕ) [NeZero q] {y Y h T : ℝ}
    (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 0 < h) (hT : 0 < T) (sign : ℝ)
    (hsgn : |sign| = 1) :
    ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,sign*t⟩ *
      (-deriv (LFunctionTrivChar q) ⟨2,sign*t⟩ / LFunctionTrivChar q ⟨2,sign*t⟩)‖ ≤
      4*Y^3/(h*T) :=
  actual_euler_tail_le (1 : DirichletCharacter ℂ q) hy hyY hh hT sign hsgn

/-- The same unit error bound for the principal factor. Both tails use
the actual principal L function at its given modulus. -/
theorem principal_horizontal_with_euler_tails (q : ℕ) [NeZero q]
    {ι : Type*} (s : Finset ι) (α : ι → ℂ) (lead : ℂ) (hL : lead ≠ 0)
    {J T y Y h c : ℝ} (hJ : 1 ≤ J) (hT : J ≤ T) (hy : 1 ≤ y) (hyY : y ≤ Y) (hh : 1 ≤ h)
    (hclo : 1/4 ≤ c) (hchi : c ≤ 2) (hheight : 10^6*(q+20)^2*(Y+1)^3 ≤ J)
    (hsep : ∀ i ∈ s, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hnorm : (∫ x : ℝ in (1/4)..2, ‖phi s α lead 1 ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α lead 1 ⟨x,-T⟩‖) ≤
      7200*Real.log (1600*q*(J+8)^2)) :
    ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,T⟩ * phi s α lead 1 ⟨x,T⟩‖ +
      ‖∫ x : ℝ in c..2, smoothingKernel y Y h ⟨x,-T⟩ * phi s α lead 1 ⟨x,-T⟩‖ +
      ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,t⟩ *
        (-deriv (LFunctionTrivChar q) ⟨2,t⟩ / LFunctionTrivChar q ⟨2,t⟩)‖ +
      ‖∫ t : ℝ in Ioi T, smoothingKernel y Y h ⟨2,-t⟩ *
        (-deriv (LFunctionTrivChar q) ⟨2,-t⟩ / LFunctionTrivChar q ⟨2,-t⟩)‖ < 1 :=
  split_horizontal_with_euler_tails (1 : DirichletCharacter ℂ q) 1 s α lead hL
    hJ hT hy hyY hh hclo hchi hheight hsep hnorm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedPrincipalEulerTail
