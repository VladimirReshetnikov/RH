import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNilpotentClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Divisibility by a generator of a radical ideal -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockRank (regular_comm)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalLocalInversion (clearMatExp)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg isCommRatAlg subst_isCommRatAlg
  inRegAlg subst_inRegAlg inRegAlg_id inRegAlg_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a m T P Y U e : PTm n}

/-- If T Y and T Y² are integral, then Y has integral value.
For F = T Y this tests divisibility of F by T from divisibility of F². -/
def radicalAt (p E a T m : PTm n) :=
  let h := Syn.shift m
  let F := matMul (Syn.shift T) (var 0) h h h
  Fm.all (inRegAlg (Syn.shift E) (Syn.shift a) h (var 0) ⟶
    integralRect (Syn.shift p) F h h ⟶
    integralRect (Syn.shift p) (matMul F (var 0) h h h) h h ⟶
    bound (Syn.shift p) (var 0) h h (ZT.ofNat zero))

ipra_subst radicalAt [subst_inRegAlg,subst_integralRect,subst_matMul,subst_bound,
  RationalMatrixAlgebra.subst_up_shift]

theorem radical_apply (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (y : Γ ⊢[PRAAx] inRegAlg E a m Y)
    (i : Γ ⊢[PRAAx] integralRect p (matMul T Y m m m) m m)
    (ii : Γ ⊢[PRAAx] integralRect p (matMul (matMul T Y m m m) Y m m m) m m) :
    Γ ⊢[PRAAx] bound p Y m m (ZT.ofNat zero) := by
  ipra_elim r at Y with [y,i,ii] using [radicalAt,subst_inRegAlg,subst_integralRect,
    subst_matMul,subst_bound]

theorem regular_power (j : PTm n) (s : Γ ⊢[PRAAx] isRatAlg E a m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) :
    Γ ⊢[PRAAx] inRegAlg E a m (power T m j) := by
  ipra_binduct j using [subst_inRegAlg,subst_power]
  · ipra_rw [power_zero] using [subst_inRegAlg]
    exact inRegAlg_id _ _ _ s
  · ipra_step [ih] with [s,t] using [subst_isRatAlg,subst_inRegAlg,subst_power]
    ipra_rw [power_succ] using [subst_inRegAlg]
    exact inRegAlg_mul s t ih

theorem radical_step (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (u : Γ ⊢[PRAAx] inRegAlg E a m U)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m P) (idem : Γ ⊢[PRAAx] idempotent P m)
    (iu : Γ ⊢[PRAAx] integralRect p U m m)
    (i : Γ ⊢[PRAAx] integralRect p (matMul T (matMul U P m m m) m m m) m m) :
    Γ ⊢[PRAAx] integralRect p (matMul U P m m m) m m := by
  let Y := matMul U P m m m
  let F := matMul T Y m m m
  have y := inRegAlg_mul s.andE₁ u reg
  have comm := regular_comm s (inRegAlg_mul s.andE₁ t y) u
  have fixed : Γ ⊢[PRAAx] matEq (matMul F P m m m) F m m := by
    refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ ?_)
    exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ idem)
  have eq : Γ ⊢[PRAAx] matEq (matMul F Y m m m) (matMul U F m m m) m m :=
    matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ comm) (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
        (matMul_congr_right _ _ _ _ fixed)))
  have ii := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) eq
    (integralRect_matMul _ _ _ _ _ _ hp iu i)
  exact integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _) (radical_apply r y i ii)

#print axioms regular_power
#print axioms radical_step

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
