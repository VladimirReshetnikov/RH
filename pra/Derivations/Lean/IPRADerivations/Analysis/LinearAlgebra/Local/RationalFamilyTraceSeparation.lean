import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceSeparation

/-! # Uniform power trace precision for finite families

A single exponent suffices for every pair of matrices in a finite
family. The maximum may include unused pair codes. Only the two
matrices being compared need to be integral at the chosen prime. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx)
open RationalArgmin (rationalEq)
open RationalCyclicAction (power sameTraces)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixTraceAndProjectors (matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m N L i j t x : PTm n} {F : PTm 2}

private def pairSeparation (F : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  traceSeparation (fstT (var 1)) (fstT z)
    (inst2 F (fstT (var 0)) (sndT z)) (inst2 F (sndT (var 0)) (sndT z))

def familyTraceSeparation (F : PTm 2) (m N L x : PTm n) :=
  mx (pairSeparation F) (succ (pairT L L)) (pairT m (pairT N x))

ipra_subst familyTraceSeparation [subst_mx,subst_pairT]

theorem traceSeparation_le_family (F : PTm 2) (m N x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (traceSeparation m N (inst2 F i x) (inst2 F j x))
      (familyTraceSeparation F m N L x) := by
  have h := Order.lt_succ_of_le (pairT_mono (le_of_lt hi) (le_of_lt hj))
  refine le_congr ?_ (.eqRefl _) (le_mx (pairSeparation F) (x := pairT m (pairT N x)) h)
  ipra_eval! [pairSeparation,subst_traceSeparation,subst_inst2]

theorem powerTrace_eq_of_family_signature (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j L)
    (ha : Γ ⊢[PRAAx] integralRect p (inst2 F i x) m m)
    (hb : Γ ⊢[PRAAx] integralRect p (inst2 F j x) m m)
    (hk : Γ ⊢[PRAAx] le (familyTraceSeparation F m N L x) k)
    (h : Γ ⊢[PRAAx] traceSignature p k m N (inst2 F i x) ≐ traceSignature p k m N (inst2 F j x))
    (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] rationalEq (matTrace (power (inst2 F i x) m (succ t)) m)
      (matTrace (power (inst2 F j x) m (succ t)) m) :=
  powerTrace_eq_of_traceSignature hp ha hb
    (le_trans (traceSeparation_le_family F m N x hi hj) hk) h ht

theorem sameTraces_of_family_signature (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j L)
    (ha : Γ ⊢[PRAAx] integralRect p (inst2 F i x) m m)
    (hb : Γ ⊢[PRAAx] integralRect p (inst2 F j x) m m)
    (hk : Γ ⊢[PRAAx] le (familyTraceSeparation F m m L x) k)
    (h : Γ ⊢[PRAAx] traceSignature p k m m (inst2 F i x) ≐ traceSignature p k m m (inst2 F j x)) :
    Γ ⊢[PRAAx] sameTraces (inst2 F i x) (inst2 F j x) m :=
  sameTraces_of_traceSignature hp ha hb
    (le_trans (traceSeparation_le_family F m m x hi hj) hk) h

#print axioms traceSeparation_le_family
#print axioms powerTrace_eq_of_family_signature
#print axioms sameTraces_of_family_signature

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
