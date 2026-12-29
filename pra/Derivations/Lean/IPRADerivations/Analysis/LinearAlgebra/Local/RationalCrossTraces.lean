import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientReplacement

/-! # Matching power traces by two integral intertwiners

Let P and R intertwine in opposite directions modulo a prime
power. If UP + RV and PU + VR are the two identities, traces
can be computed using the two summands separately. No inverse
of either intertwiner is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 23800

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalAlgebra (add_congr)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCyclicAction (power power_integral)
open RationalDivision (subtract rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixTraceAndProjectors (matTrace matTrace_mul_cyclic matTrace_add matTrace_congr_matEq)
open RationalPrimeDivisibility (sDivisible_of_atLeast scalar_residue_eq_of_agreement)
open RationalPrimeSumFloor (atLeast floor_of_equal)
open RationalDeterminantPrimeIntegral (integral_add integral_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k X Y P R U V m r : PTm n}

private theorem trace_parts (X : PTm n) {A B : PTm n}
    (e : Γ ⊢[PRAAx] matEq (matAdd A B m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] RationalArithmetic.add (matTrace (matMul A X m m m) m)
      (matTrace (matMul B X m m m) m) ≐ matTrace X m :=
  ipra_chain [← matTrace_add _ _ _,← matTrace_congr_matEq (matMul_add_left A B X m m m),
    matTrace_congr_matEq (matMul_congr_left X m m m e),matTrace_congr_matEq (matMul_id_left X m m)]

theorem trace_of_opposite_maps (hp : Γ ⊢[PRAAx] prime p)
    (iu : Γ ⊢[PRAAx] integralRect p U m r) (iv : Γ ⊢[PRAAx] integralRect p V r m)
    (em : Γ ⊢[PRAAx] matEq (matAdd (matMul U P m r m) (matMul R V m r m) m m) (identityMat m) m m)
    (er : Γ ⊢[PRAAx] matEq (matAdd (matMul P U r m r) (matMul V R r m r) r r) (identityMat r) r r)
    (go : Γ ⊢[PRAAx] modAt p k (matMul P X r m m) (matMul Y P r r m) r m)
    (back : Γ ⊢[PRAAx] modAt p k (matMul X R m m r) (matMul R Y m r r) m r) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (subtract (matTrace X m) (matTrace Y r)) := by
  have both := addAt hp (leftAt hp iu go) (rightAt hp back iv)
  have bound := trace_modAt hp both
  have l : Γ ⊢[PRAAx] matTrace
      (matAdd (matMul U (matMul P X r m m) m r m) (matMul (matMul X R m m r) V m r m) m m) m ≐
      matTrace X m :=
    ipra_chain [matTrace_add _ _ _,add_congr (matTrace_congr_matEq (matMul_assoc U P X m r m m)).eqSymm
      (ipra_chain [matTrace_congr_matEq (matMul_assoc X R V m m r m),
        matTrace_mul_cyclic X (matMul R V m r m) m m]),trace_parts X em]
  have t : Γ ⊢[PRAAx] matTrace
      (matAdd (matMul U (matMul Y P r r m) m r m) (matMul (matMul R Y m r r) V m r m) m m) m ≐
      matTrace Y r :=
    ipra_chain [matTrace_add _ _ _,add_congr
      (ipra_chain [← matTrace_congr_matEq (matMul_assoc U Y P m r r m),
        matTrace_mul_cyclic (matMul U Y m r r) P m r,
        ← matTrace_congr_matEq (matMul_assoc P U Y r m r r)])
      (ipra_chain [matTrace_mul_cyclic (matMul R Y m r r) V m r,
        ← matTrace_congr_matEq (matMul_assoc V R Y r m r r)]),trace_parts Y er]
  ipra_rw [l,t] at bound using [RationalDivision.subst_subtract,RationalPrimeSumFloor.subst_atLeast]
  exact bound

theorem signature_of_opposite_maps (N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (iu : Γ ⊢[PRAAx] integralRect p U m m) (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (em : Γ ⊢[PRAAx] matEq (matAdd (matMul U P m m m) (matMul R V m m m) m m) (identityMat m) m m)
    (er : Γ ⊢[PRAAx] matEq (matAdd (matMul P U m m m) (matMul V R m m m) m m) (identityMat m) m m)
    (go : Γ ⊢[PRAAx] modAt p k (matMul P X m m m) (matMul Y P m m m) m m)
    (back : Γ ⊢[PRAAx] modAt p k (matMul X R m m m) (matMul R Y m m m) m m) :
    Γ ⊢[PRAAx] traceSignature p k m N X ≐ traceSignature p k m N Y := by
  apply traceSignature_ext
  ipra_enter [_hi] with [hp,ix,iy,iu,iv,em,er,go,back] using [subst_prime,subst_integralRect,
    subst_matEq,subst_matAdd,subst_matMul,subst_identityMat,subst_modAt,subst_traceDigit]
  ipra_scope i _ _
  have left := quotient_powerAt (succ i) hp ix iy go
  have right := symmAt hp (quotient_powerAt (succ i) hp iy ix (symmAt hp back))
  have e := trace_of_opposite_maps hp iu iv em er left right
  have a := trace_integral hp (power_integral _ _ _ (succ i) hp ix)
  have b := trace_integral hp (power_integral _ _ _ (succ i) hp iy)
  exact scalar_residue_eq_of_agreement hp a b
    (sDivisible_of_atLeast (integral_add _ _ _ hp a (integral_negative _ _ hp b)) e)

#print axioms trace_of_opposite_maps
#print axioms signature_of_opposite_maps

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
