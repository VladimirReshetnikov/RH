import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnProbe
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicGenerators
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Exact finite test for the cyclically restricted source

The generator matrix may be wider than the inputs admitted by the
mapping property. Apply that property to copies of one generator at
a time. With zero source dimension every product vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (zeroMat integralRect_zeroMat matMul_zero_right)
open RationalColumnProbe (probes subst_probes probe subst_probe integral_probe integral_of_probes)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse left_inverse)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V T F U s d f k m X B : PTm n}

theorem RationalColumnProbe.integral_product (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] probes p (matMul X B m s k) m k s) :
    Γ ⊢[PRAAx] integralRect p (matMul X B m s k) m k := by
  ipra_cases (lt_or_le zero s) as [pos,z] with [hp,h]
  · exact integral_of_probes hp pos (wellFormedRect_matMul _ _ _ _ _) h
  ipra_rw [le_antisymm z (zero_le s)] using [subst_integralRect,subst_matMul]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (matMul_congr_right X m zero k (RationalOrthogonalBasis.matEq_zero_rows B (zeroMat zero k) k))
      (matMul_zero_right _ _ _ _)) (integralRect_zeroMat _ _ _ hp)

namespace RationalCyclicAction

theorem probe_image (hp : Γ ⊢[PRAAx] prime p) (comm : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s d f) (full : Γ ⊢[PRAAx] fullColumns F s s)
    (test : Γ ⊢[PRAAx] onGenerated p H V F U T m s d f k)
    (hb : Γ ⊢[PRAAx] integralRect p B k s) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (matMul (matMul H V m m s) (sourceGenerators T F U s d f k) m s k) B m k s) m s := by
  let Y := sourceGenerators T F U s d f k
  let J := leftInverse F s s
  let A := matMul J U s s k
  let P := jointProjector T s d f
  let R := RationalFixedColumns.matrix P A s k
  have ir := RationalIntegralBlocks.integral_of_integer hp (RationalFixedColumns.integer P A s k)
  have left := left_inverse F s s full
  have right := RationalLocalDefect.matMul_left_inv_right p J F s hp
    (RationalMetricPairing.nonzero_det_of_left_inverse J F s left) left
  have fixed := RationalFixedColumns.fixed (Γ := Γ) P A s k
  have prod : Γ ⊢[PRAAx] matEq (matMul P (matMul Y B s k s) s s s) (matMul Y B s k s) s s :=
    matEq_trans (matEq_symm (matMul_assoc P Y B s s k s)) (matMul_congr_left B s k s fixed)
  have jointX := joint_image T s d f _ _ s comm per
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) prod)
  have ra : Γ ⊢[PRAAx] matEq (matMul F A s s k) U s k :=
    matEq_trans (matEq_symm (matMul_assoc F J U s s s k)) (matEq_trans
      (matMul_congr_left U s s k right) (matMul_id_left U s k))
  have eq : Γ ⊢[PRAAx] matEq (matMul F (matMul Y B s k s) s s s) (matMul U (matMul R B k k s) s k s) s s :=
    matEq_trans (matMul_congr_right F s s s (matMul_assoc A R B s k k s))
      (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ ra))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc _ Y B m s k s) (ramified_at test jointX (integralRect_matMul _ _ _ _ _ _ hp ir hb) eq)

theorem generators_of_generated (hp : Γ ⊢[PRAAx] prime p)
    (comm : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s d f)
    (full : Γ ⊢[PRAAx] fullColumns F s s) (test : Γ ⊢[PRAAx] onGenerated p H V F U T m s d f k) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (matMul H V m m s) (sourceGenerators T F U s d f k) m s k) m k := by
  apply RationalColumnProbe.integral_product hp
  unfold probes
  ipra_enter [hj] with [hp,comm,per,full,test] using [subst_prime,subst_commuting,subst_periodic,
    subst_fullColumns,subst_onGenerated,subst_integralRect,subst_matMul,subst_sourceGenerators,subst_probe]
  exact probe_image hp comm per full test (integral_probe _ hp hj)

theorem generated_iff_generators (H V U m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (comm : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s d f) (full : Γ ⊢[PRAAx] fullColumns F s s) :
    let all := onGenerated p H V F U T m s d f k
    let test := integralRect p
      (matMul (matMul H V m m s) (sourceGenerators T F U s d f k) m s k) m k
    Γ ⊢[PRAAx] (all ⟶ test) ⋏ (test ⟶ all) :=
  .andI (.impI (generators_of_generated hp.wk comm.wk per.wk full.wk .hyp0))
    (.impI (generated_of_generators hp.wk hd.wk comm.wk full.wk .hyp0))

#print axioms generated_iff_generators
#print axioms RationalColumnProbe.integral_product
#print axioms probe_image
#print axioms generators_of_generated

end RationalCyclicAction
end LeanProofs.IPRA.Analysis
