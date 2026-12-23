import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantTwistGains

/-! # One signed threshold row for the two local tests

Start with the level threshold and add the difference up to the
stack threshold exactly at the small nonsplit primes. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential (halfThreshold subst_halfThreshold)
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeExponent.SourceData (primeThreshold singleGain subst_gainNumerator subst_smallNonsplit)
open TerminalOriginalPrimeGainSum (gainNumerator)
open TerminalOriginalPrimeLoss (smallNonsplit)

variable {Γ : List (Fm PTm 1)} (z : SourceData)

private def thresholdTerm : ZT 2 :=
  let p : PTm 2 := var 0
  let m := Syn.shift z.lifts
  let c := smallNonsplit (Syn.shift z.twist) p (Syn.shift z.far)
  let g := gainNumerator (Syn.shift z.twist) p (Syn.shift z.modulus) (Syn.shift z.conductor)
    (Syn.shift z.places) (Syn.shift z.near) (Syn.shift z.far) (Syn.shift z.base) one (Syn.shift z.rank)
  let stack := ZT.ofNat m * halfThreshold m (Syn.shift (z.baseLogDen*z.baseLogDen))
    (Syn.shift (fact z.far)) g z.signed.neg
  let base := -ZT.ofNat (eqb p (Syn.shift z.exceptionPrime)*Syn.shift (two*z.lifts*z.placeCount*z.base))
  ZT.ofNat c*(stack-base)+base

def thresholdRow : ZB := ⟨(thresholdTerm z).pos,(thresholdTerm z).neg⟩

private theorem threshold_read (p : PTm 1) :
    (thresholdRow z).val p (var 0) = ZT.ofNat (smallNonsplit z.twist p z.far)*
      (stackThreshold z p-levelThreshold z p)+levelThreshold z p := by
  change (thresholdTerm z).subst ![p,var 0] = _
  simp only [thresholdTerm,ZT.subst_add,ZT.subst_mul,ZT.subst_sub,ZT.subst_neg,ZT.subst_ofNat,
    subst_halfThreshold,subst_gainNumerator,subst_smallNonsplit,subst_eqb,PTm.subst_mul,
    subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero,one,PTm.subst_succ,PTm.subst_zero,
    stackThreshold,primeThreshold,singleGain,levelThreshold,inst2]

theorem threshold_on (p : PTm 1) (on : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one) :
    Γ ⊢[PRAAx] ZT.eq ((thresholdRow z).val p (var 0)) (stackThreshold z p) := by
  apply ZT.derive
  rw [threshold_read,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,natEq on,Q.mk_one,map_one,
    _root_.one_mul,ZT.toZ_sub,sub_add_cancel]

theorem threshold_off (p : PTm 1) (off : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq ((thresholdRow z).val p (var 0)) (levelThreshold z p) := by
  apply ZT.derive
  rw [threshold_read,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,natEq off,Q.mk_zero,map_zero]
  ring

#print axioms threshold_on
#print axioms threshold_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
