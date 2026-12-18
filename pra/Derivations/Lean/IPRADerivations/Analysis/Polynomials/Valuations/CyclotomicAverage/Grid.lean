import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixHorner
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.TwoPoints

/-!
# Adaptive evaluation and deflation on a cyclotomic grid

The level h determines the grid, while the fixed higher level H
determines the gauge. A polynomial is a sequence of N matrices.
An evaluation or a deflation can use any node, independently of N.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicMatrix (synthetic consecutive commute_nodes)
open RationalCyclicAction (gridNode subst_gridNode)
open RationalCyclotomicLattice (action subst_action restrict subst_restrict restrict_action node_integral)
open RationalBlockTriangular (matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_right)
open private matSub_anti from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
open RationalMatrixAlgebra
open RationalMatrixHorner

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h N X k : PTm n}

def valid (p U m H h N X : PTm n) :=
  prime p ⋏ action p U m H ⋏ le h H ⋏ le one N ⋏ integral input p m N X
ipra_subst valid [subst_prime,subst_action,subst_integral]

def node (p U m H h i : PTm n) := gridNode (restrict U m p H h) m p i
ipra_subst node [subst_gridNode,subst_restrict]

def value (p U m H h N X i : PTm n) := point m N X (node p U m H h i) N
ipra_subst value [subst_point,subst_node]

def divided (p U m H h N X i : PTm n) := deflate m N X (node p U m H h i)
ipra_subst divided [subst_deflate,subst_node]

theorem size (s : Γ ⊢[PRAAx] valid p U m H h N X) : Γ ⊢[PRAAx] le one N :=
  s.andE₂.andE₂.andE₂.andE₁

theorem node_int (i : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] integralRect p (node p U m H h i) m m :=
  node_integral _ s.andE₁ (restrict_action s.andE₁ s.andE₂.andE₁ s.andE₂.andE₂.andE₁)

theorem value_int (i : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] integralRect p (value p U m H h N X i) m m :=
  point_integral _ s.andE₁ (size s) (node_int i s) s.andE₂.andE₂.andE₂.andE₂

theorem divided_valid (i : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] valid p U m H h N (divided p U m H h N X i) :=
  .andI s.andE₁ (.andI s.andE₂.andE₁ (.andI s.andE₂.andE₂.andE₁ (.andI (size s)
    (deflate_integral s.andE₁ (size s) (node_int i s) s.andE₂.andE₂.andE₂.andE₂))))

theorem coeff_int (s : Γ ⊢[PRAAx] valid p U m H h N X) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] integralRect p (entry X k) m m := by
  ipra_rw [← input_at X k] using [subst_integralRect]
  exact integral_at s.andE₂.andE₂.andE₂.andE₂ hk

theorem constant_term (i : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] synthetic p U m H h i (entry X zero) (value p U m H h N X i)
      (entry (divided p U m H h N X i) zero) :=
  .andI (.andI (coeff_int s (size s)) (.andI (value_int i s) (coeff_int (divided_valid i s) (size s))))
    (deflate_remainder _ _ _ (size s))

theorem higher_term (i : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (hk : Γ ⊢[PRAAx] lt (succ k) N) :
    let Y := divided p U m H h N X i
    Γ ⊢[PRAAx] synthetic p U m H h i (entry X (succ k)) (entry Y k) (entry Y (succ k)) :=
  .andI (.andI (coeff_int s hk) (.andI (coeff_int (divided_valid i s) (le_of_lt hk))
    (coeff_int (divided_valid i s) hk))) (deflate_next _ _ _ hk)

theorem evaluation_right (i k : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] consecutive p U m H h i k (value p U m H h N X i) (value p U m H h N X (i+k))
      (value p U m H h N (divided p U m H h N X i) (i+k)) :=
  .andI (.andI (value_int _ s) (.andI (value_int _ s) (value_int _ (divided_valid _ s))))
    (deflate_evaluation _ (size s) (commute_nodes _ _ _ _ _))

theorem evaluation_left (i k : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] consecutive p U m H h i k (value p U m H h N X i) (value p U m H h N X (i+k))
      (value p U m H h N (divided p U m H h N X (i+k)) i) := by
  refine .andI (.andI (value_int _ s) (.andI (value_int _ s) (value_int _ (divided_valid _ s)))) ?_
  refine matEq_trans (matMul_congr_right _ _ _ _ (matSub_anti _ _ _ _))
    (matEq_trans (matMul_neg_right _ _ _ _ _) ?_)
  exact matEq_trans (matNeg_congr_matEq (deflate_evaluation _ (size s) (commute_nodes _ _ _ _ _)))
    (matEq_symm (matSub_anti _ _ _ _))

#print axioms divided_valid
#print axioms constant_term
#print axioms higher_term
#print axioms evaluation_right
#print axioms evaluation_left

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
