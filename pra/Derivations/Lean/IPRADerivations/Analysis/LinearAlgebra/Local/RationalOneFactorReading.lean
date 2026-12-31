import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwiningAt
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowStabilizer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Reading a single factor of an ordered product modulo a prime power

Before the selected index the product fixes W. At the selected index
the action on W becomes A, and subsequent factors preserve it. Local
integrality of A allows multiplication of the initial error on the left. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalLiftChainExchange (matProd subst_matProd matProd_zero matProd_succ)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k W A m j i B X D : PTm n}

def oneFactor (U : PTm 2) (d : PTm 1) (p k W A m j N x : PTm n) :=
  let s := fun z : PTm n => Syn.shift z
  let B := inst2 U (var 0) (s x)
  let D := inst1 d (s x)
  Fm.all (lt (var 0) (s N) ⟶
    (integralRect (s p) B D D ⋏
      (var 0 ≐ s j ⟶ intertwinesAt (s p) (s k) (s W) (s A) B (s m) D) ⋏
      (neg (var 0 ≐ s j) ⟶ fixesRows (s p) (s k) (s W) (s m) B D)))

ipra_subst oneFactor [subst_inst1,subst_inst2,subst_integralRect,subst_intertwinesAt,subst_fixesRows]

private def readingPrefix (p k W A m j i X D : PTm n) :=
  integralRect p X D D ⋏ (le i j ⟶ fixesRows p k W m X D) ⋏
    (lt j i ⟶ intertwinesAt p k W A X m D)

ipra_subst readingPrefix [subst_integralRect,subst_fixesRows,subst_intertwinesAt]

private theorem reading_step (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (prev : Γ ⊢[PRAAx] readingPrefix p k W A m j i X D)
    (term : Γ ⊢[PRAAx] integralRect p B D D ⋏
      (i ≐ j ⟶ intertwinesAt p k W A B m D) ⋏ (neg (i ≐ j) ⟶ fixesRows p k W m B D)) :
    Γ ⊢[PRAAx] readingPrefix p k W A m j (succ i) (matMul B X D D D) D := by
  ipra_obtain ⟨ix,early,late⟩ := prev
  ipra_obtain ⟨ib,hit,miss⟩ := term
  refine ipra_and [integralRect_matMul _ _ _ _ _ _ hp ib ix,?_,?_]
  · ipra_enter [lo] with [hp,ix,early,miss]
    exact fixesRows_mul hp ix (miss.impE (Common.ne_of_lt lo)) (early.impE (le_of_lt lo))
  ipra_enter [hi] with [hp,ia,ix,early,late,hit,miss]
  refine transAt hp (eqAt hp (matEq_symm (matMul_assoc W B X m D D D))) ?_
  ipra_rcases lt_or_eq_of_le (Order.le_of_lt_succ hi) as past | now with [hp,ia,ix,early,late,hit,miss]
  · have off := miss.impE (Order.ne_symm (Common.ne_of_lt past))
    exact transAt hp (rightAt hp off ix) (late.impE past)
  have stay := early.impE (Order.le_of_eq now.eqSymm)
  exact transAt hp (rightAt hp (hit.impE now.eqSymm) ix)
    (transAt hp (eqAt hp (matMul_assoc A W X m m D D)) (leftAt hp ia stay))

private theorem reading_prefix (U : PTm 2) (d : PTm 1) (N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (terms : Γ ⊢[PRAAx] oneFactor U d p k W A m j N x) :
    Γ ⊢[PRAAx] readingPrefix p k W A m j N (matProd U d N x) (inst1 d x) := by
  ipra_binduct_upto N using [subst_readingPrefix,subst_matProd,subst_inst1]
  · ipra_rw [matProd_zero] using [subst_readingPrefix]
    refine .andI (integralRect_identityMat _ _ hp) (.andI (.impI (fixesRows_id _ _ _ _ hp.wk)) (.impI ?_))
    exact le_lt_absurd _ (zero_le j) Prf.hyp0
  ipra_step [ih,hi] with [hp,ia] using
    [subst_prime,subst_integralRect,subst_readingPrefix,subst_matProd,subst_inst1]
  ipra_rw [matProd_succ] using [subst_readingPrefix]
  exact reading_step hp ia ih (terms.allOpen.wk.wk.impE hi)

theorem one_factor_reading (U : PTm 2) (d : PTm 1) (N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (hj : Γ ⊢[PRAAx] lt j N) (terms : Γ ⊢[PRAAx] oneFactor U d p k W A m j N x) :
    Γ ⊢[PRAAx] intertwinesAt p k W A (matProd U d N x) m (inst1 d x) :=
  (reading_prefix U d N x hp ia terms).andE₂.andE₂.impE hj

#print axioms subst_oneFactor
#print axioms one_factor_reading

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
