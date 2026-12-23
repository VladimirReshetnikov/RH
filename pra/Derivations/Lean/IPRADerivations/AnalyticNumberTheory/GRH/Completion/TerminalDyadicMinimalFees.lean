import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicPooledGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicTwistChoice
import IPRADerivations.Foundations.SignedCeilingRow

/-! # The least repeated prime fee for a determinant

Read the signed threshold before subtracting the index and the
valuation of the original powered product. A single signed ceiling
then gives the least integer fee that works at every copy of the
same row. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (leastRow subst_leastRow leastRow_fits leastRow_le)
open RationalPrimeValuation (value subst_value)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SignedPrimeHeight (LocalErrors)
open TerminalCorrectedGram (Data)
open TerminalIndexTable (row subst_row)
open TerminalOriginalPrimeExponent (SourceData)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val subst_val)

variable {Γ : List (Fm PTm 1)} (F : DyadicLift) (z : SourceData) (P τ width r : PTm 1)
  (a : Data 1) (R₀ : PTm 1) (f : PTm 2) (Q : PTm 1) (d : LocalErrors) (p : PTm 1)

private def minimalBody : ZT 2 :=
  let i : PTm 2 := var 0
  let x : PTm 2 := var 1
  let h := a.degree*P
  let j := row z P (τ*width) i x
  let X := ZT.ofNat two*(ZT.ofNat (Syn.shift (h*r))*(thresholdRow z).val i x) -
    ZT.ofNat two*ZT.ofNat (Syn.shift a.degree*j)
  let Y := value i (Syn.shift Q)
  let E := ZT.ofNat (Syn.shift (h*d.copies*d.exponent)*val i (Syn.shift d.order))
  let C := ZT.ofNat (Syn.shift (h*d.remainder))
  leastRow (pw two i) (Syn.shift z.lifts) X Y E C

def minimalFees : ZB :=
  let t := minimalBody z P τ width r a Q d
  ⟨t.pos,t.neg⟩

theorem minimal_at :
    let h := a.degree*P
    let i := row z P (τ*width) p (var 0)
    let X := ZT.ofNat two*(ZT.ofNat (h*r)*(thresholdRow z).val p (var 0)) -
      ZT.ofNat two*ZT.ofNat (a.degree*i)
    (minimalFees z P τ width r a Q d).val p (var 0) =
      leastRow (pw two p) z.lifts X (value p Q)
        (ZT.ofNat (h*d.copies*d.exponent*val p d.order)) (ZT.ofNat (h*d.remainder)) := by
  intro h i X
  change (minimalBody z P τ width r a Q d).subst ![p,var 0] = _
  simp only [minimalBody,subst_leastRow,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,
    subst_row,subst_value,↓Valuation.subst_val,PTm.subst_mul,pw,subst_ap2,subst_shift_unary,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,two,one,PTm.subst_succ,PTm.subst_zero,h,i,X]

private theorem change_threshold {u v : ZT 1} (eq : Γ ⊢[PRAAx] ZT.eq u v)
    (paid : Γ ⊢[PRAAx] F.localBound z P τ width r a R₀ f d p u) :
    Γ ⊢[PRAAx] F.localBound z P τ width r a R₀ f d p v := by
  dsimp only [localBound] at paid ⊢
  refine IntOrder.zle_congr ?_ rfl paid
  simp only [ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_eq eq]

variable (w : ZT 1)

theorem minimal_gain (hm : Γ ⊢[PRAAx] le one z.lifts)
    (hw : Γ ⊢[PRAAx] ZT.eq ((thresholdRow z).val p (var 0)) w)
    (rows : F.rows = minimalFees z P τ width r a (scalarPower (F.raw R₀ f z.lifts) P) d) :
    Γ ⊢[PRAAx] F.localBound z P τ width r a R₀ f d p w := by
  refine change_threshold F z P τ width r a R₀ f d p hw ?_
  dsimp only [localBound]
  rw [rows,minimal_at]
  exact leastRow_fits _ _ _ _ _ _ (pw_one_le Common.one_le_two p) hm

theorem minimal_le (hm : Γ ⊢[PRAAx] le one z.lifts)
    (hw : Γ ⊢[PRAAx] ZT.eq ((thresholdRow z).val p (var 0)) w)
    (paid : Γ ⊢[PRAAx] F.localBound z P τ width r a R₀ f d p w) :
    Γ ⊢[PRAAx] zle
      ((minimalFees z P τ width r a (scalarPower (F.raw R₀ f z.lifts) P) d).val p (var 0))
      (F.rows.val p (var 0)) := by
  rw [minimal_at]
  exact leastRow_le _ _ _ _ _ _ _ (pw_one_le Common.one_le_two p) hm
    (change_threshold F z P τ width r a R₀ f d p (ZT.eq_symm hw) paid)

#print axioms minimal_at
#print axioms minimal_gain
#print axioms minimal_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift
