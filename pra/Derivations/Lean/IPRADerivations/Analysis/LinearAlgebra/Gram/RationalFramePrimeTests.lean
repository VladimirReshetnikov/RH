import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalInversePatch
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalBlockGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalRepresentative
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAwayIntegral

/-! # Finite tests for a family of local representatives

Above D use the identity at every prime. Bounds on the two matrix
codes at the identity suffice to check that both the frame and
its inverse are integral there. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integral_above_code integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_matSub integralRect_matSub)
open RationalNegacyclic (integer_standard)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameTests (L : PTm 2) (E a H Y U h D t : PTm n) :=
  let m := U*h
  let A := frame (identityMat m) Y m
  let r := fun z : PTm n => Syn.shift z
  le (succ A) D ⋏ le (succ (ratInv A m)) D ⋏
    Fm.all (le (var 0) (r D) ⟶ prime (var 0) ⟶ localFrame (r E) (r a) (r H) (var 0)
      (inst2 L (var 0) (r t)) (r Y) (r U) (r h))

ipra_subst frameTests [subst_ratInv,subst_frame,subst_identityMat,subst_prime,subst_localFrame,
  subst_inst2]

variable {L V : PTm 2} {E a C Y U h D t p : PTm n}

theorem frame_at_prime (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] frameTests L E a (basisTraceGram E C h) Y U h D t) :
    Γ ⊢[PRAAx] localFrame E a (basisTraceGram E C h) p (point L p D (U*h) t) Y U h := by
  ipra_rcases lt_or_le D p as large | small with [hp,b,f]
  · ipra_rw [point_gt L p D (U*h) t large] using [subst_localFrame]
    exact .andI (identity_isometry _ _ b.andE₂.andE₁.andE₁)
      (integral_above_code _ _ hp (lt_of_le_of_lt f.andE₁ large))
  ipra_rw [point_le L p D (U*h) t small] using [subst_localFrame]
  have rows := f.andE₂.andE₂
  ipra_elim rows at p with [small,hp] using [subst_prime,subst_localFrame,subst_inst2]

theorem near_at_prime (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (f : Γ ⊢[PRAAx] frameTests L E a (basisTraceGram E C h) Y U h D t)
    (v : Γ ⊢[PRAAx] patched L V Y U h D t) :
    Γ ⊢[PRAAx] nearInverse p (frame (point L p D (U*h) t) Y (U*h)) V U h t := by
  unfold nearInverse
  ipra_enter [hs] with [hp,hh,f,v] using [subst_prime,subst_frameTests,subst_basisTraceGram,
    subst_patched,subst_integralRect,subst_matSub,subst_inverseColumn,subst_frame,subst_point,subst_inst2]
  ipra_scope s _ _ shifting [D,p,U,h,t]
  ipra_rcases lt_or_le D' p' as large | small with [hp,hh,f,v,hs]
  · ipra_rw [point_gt L p' D' (U'*h') t' large] using [subst_integralRect,subst_matSub,
      subst_inverseColumn,subst_frame]
    have pos := lt_congr (add_zero _) (.eqRefl _) (Order.mul_add_lt_mul hs hh)
    have inv := integral_above_code (U'*h') (U'*h') hp (lt_of_le_of_lt f.andE₂.andE₁ large)
    exact integralRect_matSub hp (integralRect_matMul _ _ _ _ _ _ hp inv
      (integral_of_integer hp (integer_standard pos))) (patched_away hp large v hs)
  ipra_rw [point_le L p' D' (U'*h') t' small] using [subst_integralRect,subst_matSub,
    subst_inverseColumn,subst_frame]
  exact patched_local hp small v hs

#print axioms subst_frameTests
#print axioms frame_at_prime
#print axioms near_at_prime

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
