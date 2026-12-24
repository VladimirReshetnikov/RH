import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTranslates

/-! # Sums of matrices acting on a common column block

The regular representation and local integrality are closed under finite sums.
If the matrices act by scalar weights on U modulo a fixed prime power,
their sum acts on U by the sum of the weights at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (integralRect_zeroMat integralRect_matAdd)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ wellFormedRect_matSum)
open RationalMatrixAlgebra (matEq_symm integralRect subst_integralRect integralRect_congr_matEq)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg inRegAlg_zero inRegAlg_add
  inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem regular_matSum (F : PTm 2) (N y m : PTm n) {E e : PTm n}
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inRegAlg (Syn.shift E) (Syn.shift e) (Syn.shift m) (inst2 F (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] inRegAlg E e m (matSum F N y m) := by
  ipra_binduct_upto N using [subst_inRegAlg,subst_matSum]
  · exact inRegAlg_congr_matEq (matEq_symm (matSum_zero F y m)) (inRegAlg_zero _ _ _)
  · ipra_step [ih,hi] using [subst_inRegAlg,subst_matSum]
    exact inRegAlg_congr_matEq (matEq_symm (matSum_succ F _ _ _))
      (inRegAlg_add ih (row.allOpen.wk.wk.impE hi))

theorem integral_matSum (F : PTm 2) (N y m : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integralRect (Syn.shift p) (inst2 F (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m))) :
    Γ ⊢[PRAAx] integralRect p (matSum F N y m) m m := by
  ipra_binduct_upto N using [subst_integralRect,subst_matSum]
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matSum F _ _ _)
      (matSum_zero F y m) (integralRect_zeroMat _ _ _ hp)
  · ipra_step [ih,hi] with [hp] using [subst_prime,subst_integralRect,subst_matSum]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matSum F _ _ _)
      (matSum_succ F _ _ _) (integralRect_matAdd _ _ _ _ _ hp ih (row.allOpen.wk.wk.impE hi))

theorem acts_matSum (F G : PTm 2) (N y z m : PTm n) {p k U r : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      acts (Syn.shift p) (Syn.shift k) (inst2 F (var 0) (Syn.shift y)) (Syn.shift U)
        (Syn.shift m) (Syn.shift r) (inst2 G (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] acts p k (matSum F N y m) U m r (ap2 (sumF G) N z) := by
  ipra_binduct_upto N using [subst_acts,subst_matSum,subst_ap2]
  · exact acts_congr hp (matEq_symm (matSum_zero F y m)) (sum_zero G z).eqSymm
      (acts_zero k U m r hp)
  · ipra_step [ih,hi] with [hp] using [subst_prime,subst_acts,subst_matSum,subst_ap2]
    exact acts_congr hp (matEq_symm (matSum_succ F _ _ _)) (sum_succ' G _ _).eqSymm
      (acts_add hp ih (row.allOpen.wk.wk.impE hi))

#print axioms regular_matSum
#print axioms integral_matSum
#print axioms acts_matSum

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
