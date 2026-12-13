import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantUnitFee

/-! At a single prime the full unit gain cancels against the new correction. Keep the original signed loss at its exact denominator before any rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul inst2_zero)
open PolynomialBisection (zle_congr zle_scale_cancel)
open Products (fact)
open GammaEulerMesh (factorial_positive)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainRounding (floor floor_bounds subst_floor)
open TerminalGainCopies (copies)
open TerminalGainFold (weighted)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalBound (A r m X H L F h : PTm n) (v R : ZT n) :=
  zle (ZT.ofNat h*(ZT.ofNat (A*r)*(ZT.ofNat (m*X*H)-ZT.ofNat L)-ZT.ofNat H*R))
    (ZT.ofNat (H*(F*A))*v)

theorem add_units (A r m X H L F h k Y : PTm n) (v R g : ZT n)
    (hh : Γ ⊢[PRAAx] le one H)
    (rounded : Γ ⊢[PRAAx] zle (ZT.ofNat (two*F*H)*g)
      (ZT.ofNat (m*(X+k*Y)*H)-ZT.ofNat L))
    (cost : Γ ⊢[PRAAx] principalBound A r m X H L F h v R) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (F*A)*v))
      (ZT.ofNat h*((ZT.ofNat (A*r*m*k*Y)+R)-ZT.ofNat (F*A)*(ZT.ofNat (two*r)*g))) := by
  unfold principalBound at cost
  apply zle_scale_cancel hh
  ipra_zle zsl cost + 𝔞 (h*A*r)*zsl rounded

theorem floor_upper (z : SourceData) (p y : PTm n)
    (hz : Γ ⊢[PRAAx] le one (scalarAt z.baseLogDen y)) :
    let Z := scalarAt z.baseLogDen y
    let F := fact (scalarAt z.far y)
    let X := inst2 (principal z) p y
    let Y := inst2 (units z) p y
    let L := inst2 z.signed.neg p y
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*F*(Z*Z))*z.rounded.val p y)
      (ZT.ofNat (scalarAt z.lifts y*(X+scalarAt z.rank y*Y)*(Z*Z))-ZT.ofNat L) := by
  intro Z F X Y L
  have eq : z.rounded.val p y = floor (z.signed.val p y) (inst2 z.divisor p y) :=
    subst_floor ![p,y] ⟨z.signed.pos,z.signed.neg⟩ z.divisor
  rw [eq,z.divisor_at]
  have pos : Γ ⊢[PRAAx] le one (two*F*(Z*Z)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (factorial_positive _))
      (Common.one_le_mul _ _ hz hz)
  refine zle_congr rfl ?_ (floor_bounds (z.signed.val p y) _ pos).andE₁
  rw [ZB.toZ_val,gain_split,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat]

#print axioms add_units
#print axioms floor_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
