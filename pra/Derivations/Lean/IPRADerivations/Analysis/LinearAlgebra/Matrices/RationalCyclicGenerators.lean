import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFixedColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedColumns

/-! # Generators for the cyclically restricted source

Apply a section of the joint kernel to the coordinates of a source
lattice. Projecting the coefficients over the integers keeps the
same list of generators valid at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse subst_leftInverse)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V T F U s d f k l m X B : PTm n}

def jointProjector (T s d f : PTm n) :=
  matMul (product T s f) (sections T s d f) s s s

def sourceGenerators (T F U s d f k : PTm n) :=
  RationalFixedColumns.columns (jointProjector T s d f) (matMul (leftInverse F s s) U s s k) s k

ipra_subst jointProjector [subst_matMul,subst_product,subst_sections]
ipra_subst sourceGenerators [RationalFixedColumns.subst_columns,subst_jointProjector,
  subst_matMul,subst_leftInverse]

theorem recover_generator (hd : Γ ⊢[PRAAx] le one d) (comm : Γ ⊢[PRAAx] commuting T s f)
    (full : Γ ⊢[PRAAx] fullColumns F s s) (hx : Γ ⊢[PRAAx] joint T s d f X l)
    (eq : Γ ⊢[PRAAx] matEq (matMul F X s s l) (matMul U B s k l) s l) :
    Γ ⊢[PRAAx] matEq (matMul (sourceGenerators T F U s d f k) B s k l) X s l := by
  apply RationalFixedColumns.recover
  · exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans
      (matMul_congr_right _ _ _ _ (matEq_symm eq)) (RationalLocalClearing.recover_left F X s s l full))
  · exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (joint_section T s d f X l hd comm hx)

theorem joint_generators (F U k : PTm n) (comm : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s d f) :
    Γ ⊢[PRAAx] joint T s d f (sourceGenerators T F U s d f k) k := by
  let A := matMul (leftInverse F s s) U s s k
  exact joint_image T s d f _ _ k comm per (matEq_trans
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (RationalFixedColumns.fixed (jointProjector T s d f) A s k))

theorem generated_of_generators (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (comm : Γ ⊢[PRAAx] commuting T s f) (full : Γ ⊢[PRAAx] fullColumns F s s)
    (test : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul H V m m s) (sourceGenerators T F U s d f k) m s k) m k) :
    Γ ⊢[PRAAx] onGenerated p H V F U T m s d f k := by
  unfold onGenerated restrictedAt
  ipra_enter [hx,hb,he] with [hp,hd,comm,full,test] using
    [subst_prime,subst_commuting,subst_fullColumns,subst_joint,subst_matEq,subst_matMul,
      subst_integralRect,subst_sourceGenerators]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (recover_generator hd comm full hx he)))
      (matEq_symm (matMul_assoc _ _ _ _ _ _ _))) (integralRect_matMul _ _ _ _ _ _ hp test hb)

#print axioms recover_generator
#print axioms joint_generators
#print axioms generated_of_generators

end LeanProofs.IPRA.Analysis.RationalCyclicAction
