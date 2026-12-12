import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossHarmonicTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossScale

/-! The original weighted local loss sum is bounded by one ninth of
the error unit at the chosen weight base. The prime logarithm mesh
is independent of the weight-base logarithm mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalOriginalPrimeLoss (level numerator)
open TerminalOriginalPrimeLossCharge (unitCharge)
open TerminalPrimeLossFiniteSum (allocation)
open TerminalPrimeLossSlots (data target weight)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderHarmonicBound (logNum)

ipra_subst level [TerminalOriginalPrimeLoss.denominator,fact]
ipra_subst unitCharge
ipra_subst data
ipra_subst logNum [LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.S,subst_ap2]

variable {Γ : List (Fm PTm 1)}

theorem source_loss_nine (cost : PTm 2) (x d N P m f a b M q M' G : PTm 1)
    (hm : Γ ⊢[PRAAx] le two m) (hN : Γ ⊢[PRAAx] le (num 8) N) (levelAbove : Γ ⊢[PRAAx] le N P)
    (hM : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le one q) (conductor : Γ ⊢[PRAAx] le q N) :
    let L := logNumerator M q N
    let F := logDenominator M N
    (Γ ⊢[PRAAx] le (level N m f b F*logNum M' G P) (unitCharge f a L (logNum M' G N)*fact N)) →
    (Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ P)) ⟶
      (inst2 cost (var 0) (Syn.shift x) ≐ numerator (Syn.shift d) (var 0) (Syn.shift N) (Syn.shift P)
        (Syn.shift m) (Syn.shift f) (Syn.shift a) (Syn.shift b) (Syn.shift L) (Syn.shift F)*
        logNum (Syn.shift M') (Syn.shift G) (var 0)))) →
    (Γ ⊢[PRAAx] le (F*(num 9*ap2 (sumF cost) (succ P) x))
      ((two*fact N)*f*a*(L*L*L)*G)) := by
  intro L F levelPaid read
  let V := logNum M' G N
  let T := unitCharge f a L V
  let C := N*num 4
  let y := data m P T (fact N)
  have positive : Γ ⊢[PRAAx] le one N := by ipra_le! with [hN]
  have fold := TerminalPrimeLossFiniteSum.paid_params cost target weight (succ P) C x y (by
    ipra_enter [inside] with [hm,positive,levelAbove,levelPaid]
      using [subst_level,subst_logNum,subst_unitCharge,fact,subst_ap2,subst_data]
    have row := TerminalPrimeLossAllRows.funded_at (Syn.shift d) (var 0) (Syn.shift N) (Syn.shift P)
      (Syn.shift m) (Syn.shift f) (Syn.shift a) (Syn.shift b) (Syn.shift L) (Syn.shift F) (Syn.shift M')
      (Syn.shift G) hm positive levelAbove levelPaid
    have readAt := read.allOpen.wk.impE inside
    simpa only [TerminalPrimeLossAllocation.available,C,y,T,V,Syn.shift,subst_pairT,subst_data,
      PTm.subst_mul,PTm.subst_num,subst_unitCharge,subst_logNum,fact,subst_ap2,PTm.subst_zero] using
      le_congr readAt.eqSymm (.eqRefl _) row)

  have mass := TerminalPrimeLossHarmonicTotal.total (Γ := Γ) m P T (fact N) N
  have h := mul_le_mul_left F (mul_le_mul_left (num 9)
    (le_congr (.eqRefl _) mass fold))
  exact le_trans (le_congr (.eqRefl _) (by unfold T V; ipra_ring) h)
    (TerminalPrimeLossScale.paid_loss M q N M' G f a hM hq hN conductor)

#print axioms source_loss_nine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossBudget
