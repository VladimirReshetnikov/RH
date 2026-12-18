import IPRADerivations.Analysis.Polynomials.Horner.SparseMatrices.Addition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTranslates

/-!
# Collecting like powers of a sparse matrix polynomial

For each term k let F(k,x) be its coefficient and G(k,x) its
exponent. The dense coefficient at i sums those F(k,x) with
G(k,x)=i. Repeated exponents and empty sums are allowed.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Sparse

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalBlockTriangular
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ wellFormedRect_matSum)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {m p x k N i : PTm n}

private def summand (F G : PTm 2) (m x k i : PTm n) := slot m (inst2 F k x) (inst2 G k x) i
ipra_subst summand [subst_slot,subst_inst2]

private def body (F G : PTm 2) : PTm 2 :=
  let a := var (n := 2) 1
  summand F G (fstT (sndT a)) (fstT a) (var 0) (sndT (sndT a))

private theorem body_at (F G : PTm 2) (m x k i : PTm n) :
    Γ ⊢[PRAAx] inst2 (body F G) k (pairT x (pairT m i)) ≐
      slot m (inst2 F k x) (inst2 G k x) i := by
  ipra_eval [body,subst_summand]

def coefficient (F G : PTm 2) (m x k i : PTm n) := matSum (body F G) k (pairT x (pairT m i)) m
ipra_subst coefficient [subst_matSum]

theorem coefficient_zero (F G : PTm 2) (m x i : PTm n) :
    Γ ⊢[PRAAx] matEq (coefficient F G m x zero i) (zeroMat m m) m m :=
  matSum_zero _ _ _

theorem coefficient_succ (F G : PTm 2) (m x k i : PTm n) :
    Γ ⊢[PRAAx] matEq (coefficient F G m x (succ k) i)
      (matAdd (coefficient F G m x k i) (slot m (inst2 F k x) (inst2 G k x) i) m m) m m :=
  matEq_trans (matSum_succ _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_of_eq (body_at _ _ _ _ _ _)))

private def packed (F G : PTm 2) : PTm 2 :=
  let a := var (n := 2) 1
  coefficient F G (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 0)

def collect (F G : PTm 2) (m N x k : PTm n) :=
  sequence (packed F G) N (pairT m (pairT x k))
ipra_subst collect [subst_sequence]

theorem collect_at (F G : PTm 2) (m x k : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (collect F G m N x k) i ≐ coefficient F G m x k i := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [packed,subst_coefficient]

theorem collect_inserts (F G : PTm 2) (m N x k : PTm n) :
    Γ ⊢[PRAAx] inserts m N (collect F G m N x k) (collect F G m N x (succ k))
      (inst2 F k x) (inst2 G k x) := by
  unfold inserts
  ipra_enter [hi] using [subst_matEq,subst_entry,subst_collect,subst_matAdd,subst_slot,subst_inst2]
  ipra_rw [collect_at _ _ _ _ _ hi,collect_at _ _ _ _ _ hi] using [subst_matEq,subst_matAdd]
  exact coefficient_succ _ _ _ _ _ _

private theorem slot_integral {C : PTm n} (e i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p C m m) :
    Γ ⊢[PRAAx] integralRect p (slot m C e i) m m := by
  ipra_cases eq_or_ne e i as [hit,miss] with [hp,h]
  · ipra_rw [slot_hit _ _ hit] using [subst_integralRect]
    exact h
  · ipra_rw [slot_miss _ _ miss] using [subst_integralRect]
    exact integralRect_zeroMat _ _ _ hp

theorem coefficient_integral (G : PTm 2) (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integral F p m k x) :
    Γ ⊢[PRAAx] integralRect p (coefficient F G m x k i) m m := by
  ipra_binduct_upto k using [subst_integralRect,subst_coefficient]
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matSum _ _ _ _)
      (coefficient_zero _ _ _ _ _) (integralRect_zeroMat _ _ _ hp)
  · ipra_step [ih,hk] with [a,hp] using [subst_integralRect,subst_coefficient,subst_prime,subst_integral]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matSum _ _ _ _)
      (coefficient_succ _ _ _ _ _ _)
      (integralRect_matAdd _ _ _ _ _ hp ih (slot_integral _ _ hp (integral_at a hk)))

theorem collect_integral (G : PTm 2) (N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integral F p m k x) :
    Γ ⊢[PRAAx] integral input p m N (collect F G m N x k) := by
  unfold integral
  ipra_enter [hi] with [hp,a] using [subst_prime,subst_integral,subst_integralRect,subst_inst2,subst_collect]
  ipra_rw [input_at,collect_at _ _ _ _ _ hi] using [subst_integralRect]
  exact coefficient_integral _ _ hp a

#print axioms coefficient_zero
#print axioms coefficient_succ
#print axioms collect_at
#print axioms collect_inserts
#print axioms coefficient_integral
#print axioms collect_integral

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Sparse
