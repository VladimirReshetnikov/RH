import IPRADerivations.Analysis.Polynomials.Horner.SparseMatrices.Coefficients
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit

/-!
# Right Horner evaluation of sparse matrix polynomials

The dense Horner value obtained by collecting like powers agrees
entrywise with the sum of the original terms. Coefficients may be
arbitrary matrices and can depend on other variables.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Sparse

open_ipra
open RationalBlockTriangular
open RationalCyclicAction (power subst_power)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalMatrixAlgebra
open private index_lt from IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Integral

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {m x k N i : PTm n}

def bounded (G : PTm 2) (x k N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ lt (inst2 G (var 0) (Syn.shift x)) (Syn.shift N))
ipra_subst bounded [subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem bounded_at (b : Γ ⊢[PRAAx] bounded G x k N) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] lt (inst2 G i x) N := by
  ipra_elim b at i with [hi] using [bounded,subst_inst2]

private def product (F G : PTm 2) (m x A i : PTm n) :=
  matMul (inst2 F i x) (power A m (inst2 G i x)) m m m
ipra_subst product [subst_matMul,subst_power,subst_inst2]

def terms (F G : PTm 2) : PTm 2 :=
  let a := var (n := 2) 1
  product F G (fstT (sndT a)) (fstT a) (sndT (sndT a)) (var 0)

theorem terms_at (F G : PTm 2) (m x A i : PTm n) :
    Γ ⊢[PRAAx] inst2 (terms F G) i (pairT x (pairT m A)) ≐
      matMul (inst2 F i x) (power A m (inst2 G i x)) m m m := by
  ipra_eval [terms,subst_product]

def evaluate (F G : PTm 2) (m x k A : PTm n) :=
  matSum (terms F G) k (pairT x (pairT m A)) m
ipra_subst evaluate [subst_matSum]

private theorem point_empty (F G : PTm 2) (m x A t : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (point m N (collect F G m N x zero) A t) (zeroMat m m) m m := by
  ipra_binduct t using [subst_matEq,subst_point,subst_collect,subst_zeroMat]
  · exact point_zero _ _ _ hN
  · ipra_step [ih] with [hN] using [subst_matEq,subst_point,subst_collect,subst_zeroMat]
    ipra_scope t sh _
    ipra_rw [point_step _ _ _ _ hN,collect_at _ _ _ _ _ (index_lt t hN)] using
      [subst_matEq,subst_matAdd]
    exact matEq_trans (matAdd_congr_matEq (coefficient_zero _ _ _ _ _)
      (matEq_trans (matMul_congr_left _ _ _ _ ih) (matMul_zero_left _ _ _ _))) (matAdd_zero_left _ _ _)

theorem point_collect (F : PTm 2) (m A : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (b : Γ ⊢[PRAAx] bounded G x k N) :
    Γ ⊢[PRAAx] matEq (point m N (collect F G m N x k) A N) (evaluate F G m x k A) m m := by
  ipra_binduct_upto k using [subst_matEq,subst_point,subst_collect,subst_evaluate]
  · exact matEq_trans (point_empty _ _ _ _ _ _ hN) (matEq_symm (matSum_zero _ _ _))
  · ipra_step [ih,hi] with [b] using [subst_matEq,subst_point,subst_collect,subst_evaluate,subst_bounded]
    ipra_scope i sh _
    refine matEq_trans (point_insert (sh A) (collect_inserts F G _ _ _ _) (bounded_at b hi)) ?_
    exact matEq_trans (matAdd_congr_matEq ih (matEq_symm (matEq_of_eq (terms_at _ _ _ _ _ _))))
      (matEq_symm (matSum_succ _ _ _ _))

#print axioms bounded_at
#print axioms terms_at
#print axioms point_collect

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Sparse
