import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeNorm

/-! Compare the native Hermitian factor at a displaced lattice
point to its fixed denominator-one name. Only the latter's
regularity constant enters the budget. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiHermitianBasis (normNumerator exponentDenominator denominator_positive)
open TerminalVacuumJacobiHermitianSection (factorData factor_at factorClock)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaSlopeNorm (slope norm_bounds)
open TerminalVacuumJacobiSigmaWeightDecay (cost observed)
open TerminalVacuumJacobiSignedGeometry (size)
open TerminalVacuumJacobiTransitionName (budget against_radial_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def charge (d : PTm n) (u v : ZT n) := cost (slope d u v)+budget d (normNumerator d u v)

private theorem clear (U d c e N A C L : PTm n)
    (scale : Γ ⊢[PRAAx] le c ((two*d)*e))
    (diff : Γ ⊢[PRAAx] le (U*A) (U*(N*N*C)+L*(N*N)) ⋏ le (U*(N*N*C)) (U*A+L*(N*N))) :
    let B := e*exponentDenominator d N
    let D := e*exponentDenominator d one
    Γ ⊢[PRAAx] le (U*(c*A*D)) (U*(c*C*B)+L*B*D) ⋏
      le (U*(c*C*B)) (U*(c*A*D)+L*B*D) := by
  dsimp only [exponentDenominator]
  exact .andI (by ipra_le 2*𝔞 d*𝔞 e*(𝔞 c*sl diff.andE₁+𝔞 L*𝔞 N^2*sl scale))
    (by ipra_le 2*𝔞 d*𝔞 e*(𝔞 c*sl diff.andE₂+𝔞 L*𝔞 N^2*sl scale))

theorem factor_near (N d t j : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (small : Γ ⊢[PRAAx] le (unit t*size a b) N) (late : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 tF j (factorData N d (displace N a u) (displace N b v)))
      (ap2 tF j (factorData one d u v)) (charge d u v) (unit t) := by
  let x := displace N a u
  let y := displace N b v
  let p := factorClock d j x y
  have hp : Γ ⊢[PRAAx] le t p := le_trans late (le_add_right _ _)
  have co := coefficient_range d p hd
  have hU := unit_positive (Γ := Γ) t
  have base := denominator_positive d one hd (le_refl _)
  have paid := clear (unit t) d (numerator d p) (denominator p) N _ _ _ co.andE₂.andE₂
    (norm_bounds _ N d a b u v hU small)
  have near := observed p t _ _ _ _ _ hp
    (Common.one_le_mul _ _ co.andE₁ (denominator_positive d N hd hN))
    (Common.one_le_mul _ _ co.andE₁ base) paid.andE₁ paid.andE₂
  have target := against_radial_name p p _ (normNumerator d u v) d t j base hd hp hp late
  exact distance_congr (factor_at N d j x y).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU near target)

#print axioms factor_near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeFactor
