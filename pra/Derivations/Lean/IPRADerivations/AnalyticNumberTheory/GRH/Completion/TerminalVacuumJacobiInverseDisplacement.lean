import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDisplacementSnapshot

/-! The reciprocal signed step converges at independently late CM
snapshots. A physical inverse-step bound pays the error uniformly in
the representation denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiInverseDisplacement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianNameReciprocal (inverse_difference)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalLowerBounds (inverse_bound norm_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (reciprocal bounded_product bound_congr)
open TerminalVacuumJacobiDisplacementSnapshot (snapshot_close)
open TerminalVacuumJacobiSignedGeometry (displacement displacement_lower size)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The original reciprocal computation has a quantitative two-sample
bound from the signed step's uniform clearance at both snapshots. -/
theorem inverse_close (d r s N : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (displacement d r N u v)) (reciprocal (displacement d s N u v))
      ((num 4*N)*(num 4*N)*(zabs v*(unit r+unit s))) ((size u v*size u v)*(N*(unit r*unit s))) := by
  let X := displacement d r N u v
  let Y := displacement d s N u v
  let m := size u v
  let C := num 4*N
  let P := zabs v*(unit r+unit s)
  let Q := N*(unit r*unit s)
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_mul _ _ (by ipra_le!) hN
  have hQ : Γ ⊢[PRAAx] le one Q := Common.one_le_mul _ _ hN
    (Common.one_le_mul _ _ (unit_positive _) (unit_positive _))
  have a := displacement_lower d r N u v hd hN
  have b := displacement_lower d s N u v hd hN
  have nr := inverse_bound X m C step hC a
  have ns := inverse_bound Y m C step hC b
  have sx := norm_positive X m C step hC a
  have sy := norm_positive Y m C step hC b
  have diff := distance_symmetric X Y P Q hQ (snapshot_close d r s N u v hN)
  have mid := bounded_product _ _ _ _ _ _ step hQ nr diff
  have all := bounded_product _ _ _ _ _ _ (Common.one_le_mul _ _ step hQ) step mid ns
  change Γ ⊢[PRAAx] distanceBounded (reciprocal X) (reciprocal Y) (C*C*P) (m*m*Q)
  exact bound_congr (inverse_difference X Y sx sy).eqSymm (by ipra_ring) (by ipra_ring) all

/-- At independently later CM snapshots the reciprocal errors are at
most `32*A/2^t`, with A bounding the inverse physical step. -/
theorem inverse_later (d r s N A t : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) (relative : Γ ⊢[PRAAx] le N (A*size u v))
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (displacement d r N u v)) (reciprocal (displacement d s N u v))
      (num 32*A) (unit t) := by
  let m := size u v
  let U := unit r
  let V := unit s
  let W := unit t
  have q : Γ ⊢[PRAAx] le ((U+V)*W) (two*(U*V)) := by
    ipra_le 𝔞 U*sl (unit_monotone hs)+𝔞 V*sl (unit_monotone hr)
  have vBound : Γ ⊢[PRAAx] le (zabs v) m := le_add_left _ _
  have geom := Common.mul_le_mul relative vBound
  have product := Common.mul_le_mul geom q
  have fit : Γ ⊢[PRAAx] le
      (((num 4*N)*(num 4*N)*(zabs v*(U+V)))*W) ((num 32*A)*((m*m)*(N*(U*V)))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 16*N) product)
  have hD := Common.one_le_mul _ _ (Common.one_le_mul _ _ step step)
    (Common.one_le_mul _ _ hN (Common.one_le_mul _ _ (unit_positive (Γ := Γ) r) (unit_positive s)))
  exact distance_radius_mono _ _ _ _ _ _ hD (unit_positive t) fit (inverse_close d r s N u v hN hd step)

#print axioms inverse_close
#print axioms inverse_later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiInverseDisplacement
