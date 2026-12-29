import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientPowers
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalResidueTriangle

/-! # Power traces after changing a quotient action

Cyclic trace turns the correction on the full space into the difference
of the compressed traces. Agreement on the quotient then gives agreement
on the full space at the very same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (power power_integral)
open RationalDivision (subtract rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matTrace matTrace_mul_cyclic matTrace_sub
  matTrace_congr_matEq)
open RationalPrimeDivisibility (subtract_trans_at)
open RationalPrimeSumFloor (atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k T Q J W Z A B r m : PTm n}

theorem quotientCorrection.trace (A B J Q r m : PTm n) :
    let c := fun X => matMul (matMul Q X m r r) J m r m
    Γ ⊢[PRAAx] subtract (matTrace (quotientCorrection A B J Q r m) r) (matTrace B r) ≐
      subtract (matTrace (c A) m) (matTrace (c B) m) := by
  intro c
  let V := matSub (matMul A J r r m) (matMul B J r r m) r m
  have d : Γ ⊢[PRAAx] matEq (matSub (quotientCorrection A B J Q r m) B r r)
      (matMul V Q r m r) r r := by
    unfold quotientCorrection V
    ipra_mat_expr
  have e : Γ ⊢[PRAAx] matEq (matMul Q V m r m) (matSub (c A) (c B) m m) m m := by
    unfold c V
    ipra_mat_expr
  exact ipra_chain [← matTrace_sub (quotientCorrection A B J Q r m) B r,matTrace_congr_matEq d,
    matTrace_mul_cyclic V Q r m,matTrace_congr_matEq e,matTrace_sub (c A) (c B) m]

theorem quotientCorrection.traceAt (hp : Γ ⊢[PRAAx] prime p)
    (corr : Γ ⊢[PRAAx] modAt p k A (quotientCorrection A B J Q r m) r r)
    (newAct : Γ ⊢[PRAAx] modAt p k (matMul (matMul Q A m r r) J m r m) Z m m)
    (oldAct : Γ ⊢[PRAAx] modAt p k (matMul (matMul Q B m r r) J m r m) W m m)
    (tr : Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (subtract (matTrace Z m) (matTrace W m))) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (subtract (matTrace A r) (matTrace B r)) := by
  refine subtract_trans_at hp (trace_modAt hp corr) ?_
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (quotientCorrection.trace A B J Q r m))
    (subtract_trans_at hp (trace_modAt hp newAct)
      (subtract_trans_at hp tr (trace_modAt hp (symmAt hp oldAct))))

theorem replaceQuotient.traceAt (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (iq : Γ ⊢[PRAAx] integralRect p Q m r)
    (ij : Γ ⊢[PRAAx] integralRect p J r m) (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (sec : Γ ⊢[PRAAx] modAt p k (matMul Q J m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul Q T m r r) (matMul W Q m m r) m r)
    (tr : Γ ⊢[PRAAx] atLeast p (ZT.ofNat k)
      (subtract (matTrace (power Z m i) m) (matTrace (power W m i) m))) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k)
      (subtract (matTrace (power (replaceQuotient T Q J Z r m) r i) r)
        (matTrace (power T r i) r)) := by
  have iS := replaceQuotient.integral hp it iq ij iz
  have link := replaceQuotient.action hp iq ij iw iz sec act
  exact quotientCorrection.traceAt hp (replaceQuotient.powerAt i hp it iq ij iw iz sec act)
    (quotient_compressAt hp ij (power_integral _ _ _ i hp iz) sec (quotient_powerAt i hp iS iz link))
    (quotient_compressAt hp ij (power_integral _ _ _ i hp iw) sec (quotient_powerAt i hp it iw act)) tr

#print axioms quotientCorrection.trace
#print axioms quotientCorrection.traceAt
#print axioms replaceQuotient.traceAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
