import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPreimageRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTrivialRestriction

/-! # Change the output coordinates of local integrality tests

When the tested rows are local integral combinations of another
table, any of the three source restrictions can be checked using
that table. The source lattice and the cyclic differences are fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V m G A l s B F T d f U k X : PTm n}

def controlledBy (p H V m G A l s : PTm n) :=
  let test := fun (H V m : PTm n) =>
    let Y := matMul (Syn.shift H) (Syn.shift V) (Syn.shift m) (Syn.shift m) (Syn.shift s)
    integralRect (Syn.shift p) (matMul Y (var 0) (Syn.shift m)
      (Syn.shift s) (Syn.shift s)) (Syn.shift m) (Syn.shift s)
  Fm.all (test G A l ⟶ test H V m)

ipra_subst controlledBy [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_matMul]

theorem controlled_at (h : Γ ⊢[PRAAx] controlledBy p H V m G A l s)
    (src : Γ ⊢[PRAAx] integralRect p (matMul (matMul G A l l s) X l s s) l s) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul H V m m s) X m s s) m s := by
  dsimp only [controlledBy] at h
  ipra_elim h at X with [src] using [subst_matMul,subst_integralRect]

theorem controlled_of_factor (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p B m l)
    (eq : Γ ⊢[PRAAx] matEq (matMul H V m m s) (matMul B (matMul G A l l s) m l s) m s) :
    Γ ⊢[PRAAx] controlledBy p H V m G A l s := by
  dsimp only [controlledBy]
  ipra_enter [src] with [hp,int,eq] using [subst_prime,subst_integralRect,subst_matMul,subst_matEq]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matMul_congr_left _ _ _ _ eq) (matMul_assoc _ _ _ _ _ _ _))
    (integralRect_matMul _ _ _ _ _ _ hp int src)

theorem preimage_of_control (h : Γ ⊢[PRAAx] controlledBy p H V m G A l s)
    (test : Γ ⊢[PRAAx] onPreimage p G A F U T l s d f k) :
    Γ ⊢[PRAAx] onPreimage p H V F U T m s d f k := by
  dsimp only [onPreimage]
  ipra_enter [hx,hi,hu] with [h,test] using [subst_controlledBy,subst_onPreimage,subst_matMul,
    subst_joint,subst_integralRect]
  exact controlled_at h (preimage_at test hx hi hu)

theorem generated_of_control (h : Γ ⊢[PRAAx] controlledBy p H V m G A l s)
    (test : Γ ⊢[PRAAx] onGenerated p G A F U T l s d f k) :
    Γ ⊢[PRAAx] onGenerated p H V F U T m s d f k := by
  unfold onGenerated restrictedAt
  ipra_enter [hx,hb,he] with [h,test] using [subst_controlledBy,subst_onGenerated,subst_matMul,
    subst_joint,subst_integralRect,subst_matEq]
  exact controlled_at h (ramified_at test hx hb he)

theorem integral_of_control (h : Γ ⊢[PRAAx] controlledBy p H V m G A l s)
    (test : Γ ⊢[PRAAx] onIntegralRamified p G A F T l s d f) :
    Γ ⊢[PRAAx] onIntegralRamified p H V F T m s d f := by
  unfold onIntegralRamified
  ipra_enter [hx,hi] with [h,test] using [subst_controlledBy,subst_onIntegralRamified,
    subst_joint,subst_integralRect,subst_matMul]
  exact controlled_at h (integral_ramified_at test hx hi)

#print axioms controlled_of_factor
#print axioms preimage_of_control
#print axioms generated_of_control
#print axioms integral_of_control

end LeanProofs.IPRA.Analysis.RationalCyclicAction
