import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel

/-! # Action on the final summand shared by two frames

Evaluate both coordinate systems on the same columns. Their positive
and constraint rows vanish, so the graph equation acts on the final
summand by the change of final coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (bot)
open RationalBlockRank (stack_zero)
open RationalBlockTriangular (zeroMat matAdd matMul_vcat_left matEq_vcatMat
  matMul_zero_left matMul_zero_right matAdd_congr_matEq matAdd_zero_right)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B X Y Z V U K p h r d m : PTm n}

theorem frame_coordinates (x : Coordinates n)
    (fr : Γ ⊢[PRAAx] x.frame F p h r d)
    (eq : Γ ⊢[PRAAx] matEq Z (matMul F (vcatMat X V r h m) d (r+h) m) d m) :
    Γ ⊢[PRAAx] matEq (matMul x.pos Z p d m) (zeroMat p m) p m ⋏
      matEq (matMul x.constraint Z r d m) (zeroMat r m) r m ⋏
      matEq (matMul x.negPart Z h d m) V h m := by
  let W := vcatMat X V r h m
  have read (L a : PTm n) := matEq_trans (matMul_congr_right L a d m eq)
    (matEq_symm (matMul_assoc L F W a d (r+h) m))
  have kill (L a : PTm n)
      (ker : Γ ⊢[PRAAx] matEq (matMul L F a d (r+h)) (zeroMat a (r+h)) a (r+h)) :=
    matEq_trans (read L a) (matEq_trans (matMul_congr_left W _ _ _ ker) (matMul_zero_left _ _ _ _))
  have last := matEq_trans fr.andE₂.andE₂ (matEq_symm (last_reader r h))
  exact .andI (kill _ _ fr.andE₁) (.andI (kill _ _ fr.andE₂.andE₁)
    (matEq_trans (read x.negPart h) (matEq_trans (matMul_congr_left W _ _ _ last) (bot X V r h m))))

theorem shared_action (x y : Coordinates n)
    (front : Γ ⊢[PRAAx] x.frame F p h r d)
    (back : Γ ⊢[PRAAx] y.frame B p h r d)
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) r h h) d (r+h) h)
      (matMul F (vcatMat X V r h h) d (r+h) h) d h)
    (graph : Γ ⊢[PRAAx] matEq (matMul U (x.exchangeWith y p h d) (p+h) (p+h) d)
      (matAdd (y.exchangeWith x p h d) (matMul K (x.system y r r d) (p+h) (r+r) d) (p+h) d)
      (p+h) d) :
    Γ ⊢[PRAAx] matEq (matMul U (inclusion p h) (p+h) (p+h) h)
      (matMul (inclusion p h) V (p+h) h h) (p+h) h := by
  let W := matMul B (vcatMat Y (identityMat h) r h h) d (r+h) h
  let R := x.system y r r d
  ipra_rcases x.frame_coordinates front last as ⟨px,cx,nx⟩
  ipra_rcases y.frame_coordinates back (matEq_refl W d h) as ⟨py,cy,ny⟩
  have src := matEq_trans (matMul_vcat_left _ _ W p h d h) (matEq_vcatMat px ny)
  have tgt := matEq_trans (matMul_vcat_left _ _ W p h d h) (matEq_vcatMat py nx)
  have vanish := matEq_trans (matMul_assoc K R W (p+h) (r+r) d h)
    (matEq_trans (matMul_congr_right K _ _ _ (stack_zero cx cy)) (matMul_zero_right _ _ _ _))
  have read := matEq_trans (matMul_add_left _ _ W (p+h) d h)
    (matEq_trans (matAdd_congr_matEq tgt vanish) (matAdd_zero_right _ _ _))
  refine matEq_trans (matMul_congr_right U _ _ _ (matEq_symm src))
    (matEq_trans (matEq_symm (matMul_assoc U _ W (p+h) (p+h) d h)) ?_)
  exact matEq_trans (matMul_congr_left W _ _ _ graph) (matEq_trans read
    (matEq_symm (matEq_trans (matMul_vcat_left _ _ V p h h h)
      (matEq_vcatMat (matMul_zero_left _ _ _ _) (matMul_id_left V h h)))))

#print axioms frame_coordinates
#print axioms shared_action

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
