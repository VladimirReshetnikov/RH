import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMultiplierLattice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicTwistChoice

/-! # Exact volume fee for a prescribed gamma row

The volume row enters the multiplier inequality with coefficient one.
Subtract the other contributions at each prime. This gives equality
at the requested threshold without rounding or a divisibility test. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra


open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (value subst_value)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open TerminalCorrectedGram (Data)
open TerminalDeterminantProduct (thresholdRow)
open TerminalEmbeddingCost (amount)
open TerminalIndexTable (row subst_row)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)} (z : SourceData) (P τ d r : PTm 1)
  (a : Data 1) (G : ZB) (g v U : PTm 1)

private def volumeTerm : ZT 2 :=
  let i : PTm 2 := var 0
  let x : PTm 2 := var 1
  let h := a.degree*P
  let u := Syn.shift (a.auxiliary r)
  let w := (thresholdRow z).val i x
  ZT.ofNat two*(ZT.ofNat (Syn.shift (h*r))*w) -
    (ZT.ofNat two*ZT.ofNat (Syn.shift a.degree*row z P (τ*d) i x) + ZT.ofNat u*G.val i x) -
    (value i (Syn.shift (scalarPower U P)) +
      ZT.ofNat (Syn.shift h)*(ZT.ofNat u*value i (Syn.shift g) + value i (Syn.shift v)))

def exactVolume : ZB :=
  let f := volumeTerm z P τ d r a G g v U
  ⟨f.pos,f.neg⟩

theorem exact_volume_at (p : PTm 1) :
    let h := a.degree*P
    let u := a.auxiliary r
    let w := (thresholdRow z).val p (var 0)
    (exactVolume z P τ d r a G g v U).val p (var 0) =
      ZT.ofNat two*(ZT.ofNat (h*r)*w) -
        (ZT.ofNat two*ZT.ofNat (a.degree*row z P (τ*d) p (var 0)) + ZT.ofNat u*G.val p (var 0)) -
        (value p (scalarPower U P) + ZT.ofNat h*(ZT.ofNat u*value p g + value p v)) := by
  intro h u w
  change (volumeTerm z P τ d r a G g v U).subst ![p,var 0] = _
  simp only [volumeTerm,ZT.subst_sub,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,
    subst_row,subst_value,PTm.subst_mul,subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,two,one,PTm.subst_succ,PTm.subst_zero,h,u,w]

theorem volume_gain_iff (V : ZB) (p : PTm 1) (w : ZT 1)
    (hw : Γ ⊢[PRAAx] ZT.eq ((thresholdRow z).val p (var 0)) w) :
    (Γ ⊢[PRAAx] multiplierGain z P τ d r a G V g v U p w) ↔
    (Γ ⊢[PRAAx] zle ((exactVolume z P τ d r a G g v U).val p (var 0)) (V.val p (var 0))) := by
  unfold multiplierGain multiplierTarget amount
  rw [exact_volume_at]
  constructor
  · intro h
    ipra_zle zsl h with -𝔞 (two*(a.degree*P*r)) * ZT.toZ_eq hw
  · intro h
    ipra_zle zsl h with 𝔞 (two*(a.degree*P*r)) * ZT.toZ_eq hw

theorem exact_volume_gain (p : PTm 1) (w : ZT 1)
    (hw : Γ ⊢[PRAAx] ZT.eq ((thresholdRow z).val p (var 0)) w) :
    let V := exactVolume z P τ d r a G g v U
    Γ ⊢[PRAAx] multiplierGain z P τ d r a G V g v U p w :=
  (volume_gain_iff z P τ d r a G g v U _ p w hw).mpr (by ipra_zle 0)

#print axioms exact_volume_at
#print axioms volume_gain_iff
#print axioms exact_volume_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
