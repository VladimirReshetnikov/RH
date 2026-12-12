import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGainSum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeLoss
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! The literal local valuation exponents use the original finite
place gain and the original allowed loss at the common denominator
(2,N!,F^2). Prime-log weights are evaluated independently. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open TerminalOriginalPrimeGainSum (gainNumerator)
open TerminalOriginalPrimeLoss (denominator numerator smallNonsplit liftMultiplier ordinary level)
open PrimeRemainderHarmonicBound (logNum)
open SignedGammaWindowSelection.Grid (scalarAt)

/-- The objects held fixed during the prime sweep. The two log fields
refer to the weight base. The sweep can use a separate prime log mesh. -/
structure SourceData where
  twist : PTm 1
  modulus : PTm 1
  conductor : PTm 1
  places : PTm 1
  near : PTm 1
  far : PTm 1
  base : PTm 1
  lifts : PTm 1
  rank : PTm 1
  placeCount : PTm 1
  exceptionPrime : PTm 1
  baseLogNum : PTm 1
  baseLogDen : PTm 1

private def lift (p : PTm 1) : PTm 2 := Syn.subst (fun _ => var 1) p

namespace SourceData

def signed (s : SourceData) : ZB :=
  let p : PTm 2 := var 0
  let F := lift s.baseLogDen
  let N := lift s.far
  let b := lift s.base
  let m := lift s.lifts
  let d := lift s.twist
  let x := lift s.near
  ⟨gainNumerator d p (lift s.modulus) (lift s.conductor) (lift s.places) x N b m (lift s.rank)*(F*F),
    numerator d p N (lift s.exceptionPrime) m (lift s.placeCount) (x*b) b (lift s.baseLogNum) F⟩

def divisor (s : SourceData) : PTm 2 := denominator (lift s.far) (lift s.baseLogDen)

/-- The value table whose signed rows supply the local exponents. -/
def rounded (s : SourceData) : ZB := TerminalGainFold.rounded s.signed s.divisor

def lossCost (s : SourceData) (M G : PTm 1) : PTm 2 :=
  s.signed.neg*logNum (lift M) (lift G) (var 0)

ipra_subst denominator [fact]
ipra_subst gainNumerator [TerminalOriginalPrimeGainSum.subst_data]
ipra_subst smallNonsplit [subst_isP,sg,subst_inst2]
ipra_subst liftMultiplier [sg,rem,subst_ap2,PTm.subst_pred]
ipra_subst ordinary [fact,quo,subst_ap2,subst_liftMultiplier]
ipra_subst level [subst_denominator]
ipra_subst numerator [subst_smallNonsplit,subst_ordinary,subst_level]
ipra_subst logNum [LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.S,subst_ap2]

variable {n : ℕ}

theorem divisor_at (s : SourceData) (i y : PTm n) :
    inst2 s.divisor i y = denominator (scalarAt s.far y) (scalarAt s.baseLogDen y) := by
  simp only [divisor,inst2,subst_denominator,lift,scalarAt,Syn.subst_subst,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem loss_at (s : SourceData) (i y : PTm n) :
    inst2 s.signed.neg i y =
      numerator (scalarAt s.twist y) i (scalarAt s.far y) (scalarAt s.exceptionPrime y)
        (scalarAt s.lifts y) (scalarAt s.placeCount y) (scalarAt s.near y*scalarAt s.base y)
        (scalarAt s.base y) (scalarAt s.baseLogNum y) (scalarAt s.baseLogDen y) := by
  simp only [signed,inst2,subst_numerator,lift,scalarAt,Syn.subst_subst,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul]

theorem loss_cost_at (s : SourceData) (M G : PTm 1) (i y : PTm n) :
    inst2 (s.lossCost M G) i y =
      numerator (scalarAt s.twist y) i (scalarAt s.far y) (scalarAt s.exceptionPrime y)
        (scalarAt s.lifts y) (scalarAt s.placeCount y) (scalarAt s.near y*scalarAt s.base y)
        (scalarAt s.base y) (scalarAt s.baseLogNum y) (scalarAt s.baseLogDen y)*
        logNum (scalarAt M y) (scalarAt G y) i := by
  unfold lossCost
  rw [LeanProofs.IPRA.SumTactics.inst2_mul,s.loss_at]
  simp only [inst2,subst_logNum,lift,scalarAt,Syn.subst_subst,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem gain_at (s : SourceData) (i y : PTm n) :
    inst2 s.signed.pos i y =
      gainNumerator (scalarAt s.twist y) i (scalarAt s.modulus y) (scalarAt s.conductor y)
        (scalarAt s.places y) (scalarAt s.near y) (scalarAt s.far y) (scalarAt s.base y)
        (scalarAt s.lifts y) (scalarAt s.rank y)*(scalarAt s.baseLogDen y*scalarAt s.baseLogDen y) := by
  simp only [signed,inst2,subst_gainNumerator,lift,scalarAt,Syn.subst_subst,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul]

#print axioms gain_at
#print axioms loss_cost_at

end SourceData
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent
