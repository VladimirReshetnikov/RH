import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # Search for the first dependent pair of prefixes

The result counts complete independent blocks. If no prefix fails,
it equals the block limit. The zero-width case needs no positivity
assumptions on the dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula bounded_decidable leastAt leastAt_le leastAt_bound leastAt_hit subst_pack)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (kernel)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (matEqB matEq_zero_cols)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B d h t j : PTm n}

private def prefixTest : BFm 5 :=
  let w := var 0 * var 4 + var 4
  matEqB (kernel (system (var 2) (var 1) (var 3) w w) (var 3) (w+w))
    (zeroMat (w+w) (w+w)) (w+w) (w+w)

def prefixRank (A B d h t : PTm n) :=
  leastAt (.not prefixTest) t ![A,B,d,h]

theorem subst_prefixRank {m : ℕ} (σ : Fin n → PTm m) (A B d h t : PTm n) :
    Syn.subst σ (prefixRank A B d h t) =
      prefixRank (Syn.subst σ A) (Syn.subst σ B) (Syn.subst σ d) (Syn.subst σ h) (Syn.subst σ t) := by
  simp only [prefixRank,leastAt,wit,Search.mu,subst_ap2,subst_pack]
  congr 2
  funext i
  fin_cases i <;> rfl

private theorem test_at (A B d h j : PTm n) :
    (formula prefixTest).subst (Fin.cons j ![A,B,d,h]) = independent A B d (j*h+h) := by
  change (independent _ _ _ _).subst _ = _
  simp only [subst_independent,PTm.subst_add,PTm.subst_mul,Syn.subst_var]
  rfl

private theorem failure_at (A B d h j : PTm n) :
    (formula (.not prefixTest)).subst (Fin.cons j ![A,B,d,h]) = neg (independent A B d (j*h+h)) := by
  rw [← test_at]
  rfl

theorem prefixRank_le (A B d h t : PTm n) : Γ ⊢[PRAAx] le (prefixRank A B d h t) t :=
  leastAt_bound (.not prefixTest) t ![A,B,d,h]

theorem prefixRank_hit (lt : Γ ⊢[PRAAx] lt (prefixRank A B d h t) t) :
    Γ ⊢[PRAAx] neg (independent A B d (prefixRank A B d h t*h+h)) := by
  rw [← failure_at]
  exact leastAt_hit (.not prefixTest) t ![A,B,d,h] lt

theorem prefixRank_before (early : Γ ⊢[PRAAx] lt j (prefixRank A B d h t)) :
    Γ ⊢[PRAAx] independent A B d (j*h+h) := by
  have dec := bounded_decidable (Γ := Γ) prefixTest (Fin.cons j ![A,B,d,h])
  rw [test_at] at dec
  refine .orE dec Prf.hyp0 ?_
  have hit := leastAt_le (Γ := neg (independent A B d (j*h+h)) :: Γ)
    (.not prefixTest) t ![A,B,d,h] (j := j) (by rw [failure_at]; exact Prf.hyp0)
  exact le_lt_absurd _ hit early.wk

theorem independent_empty (A B d : PTm n) : Γ ⊢[PRAAx] independent A B d zero := by
  unfold independent
  ipra_rw [zero_add zero] using [subst_matEq]
  exact matEq_zero_cols _ _ _

theorem prefixRank_independent (A B d h t : PTm n) :
    Γ ⊢[PRAAx] independent A B d (prefixRank A B d h t*h) := by
  let j := prefixRank A B d h t
  refine .orE (lt_or_eq_of_le (zero_le j)) ?_ ?_
  · have pos := Common.pos_of_one_le (a := j) (Γ := lt zero j :: Γ) Prf.hyp0
    have step : lt zero j :: Γ ⊢[PRAAx] j*h ≐ pred j*h+h := by
      exact (congrMul pos (.eqRefl h)).eqTrans (by ipra_ring)
    ipra_rw [step] using [subst_independent]
    exact prefixRank_before (Common.pred_lt pos)
  · have eq : (zero ≐ j) :: Γ ⊢[PRAAx] zero ≐ j := Prf.hyp0
    ipra_rw [← eq,zero_mul h] using [subst_independent]
    exact independent_empty A B d

#print axioms prefixRank_le
#print axioms prefixRank_hit
#print axioms prefixRank_before
#print axioms independent_empty
#print axioms prefixRank_independent

end LeanProofs.IPRA.Analysis.RationalTailSystem
