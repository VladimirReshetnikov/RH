import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoiceVariables
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameComparisonTable

/-! # Transport a single admissible lift through the common dimensions -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockTriangular (matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)
open OrbitMap (padded splitAction)

namespace FrameChoice

variable {C : Motion} {F : RationalBlockRank.KernelFamily} {D : Data n} {Y : Lift n}
variable {N x y : PTm n}

private def rowAdmissible (D : Data n) (Y : Lift n) (N W M b h : PTm n) :=
  admissible D Y W M (N*h) b N h

private theorem inst_rowAdmissible (D : Data n) (Y : Lift n) (N W M b h : PTm (n+1))
    (t : PTm n) :
    (rowAdmissible (D.reindex (fun i => var i.succ)) (Y.reindex (fun i => var i.succ))
      N W M b h).subst (Syn.inst t) =
    rowAdmissible D Y (Syn.subst (Syn.inst t) N) (Syn.subst (Syn.inst t) W)
      (Syn.subst (Syn.inst t) M) (Syn.subst (Syn.inst t) b) (Syn.subst (Syn.inst t) h) := by
  unfold rowAdmissible
  rw [subst_admissible,PTm.subst_mul]
  have e : (fun i : Fin n => Syn.subst (Syn.inst t) (var i.succ)) = var := by
    funext i
    simp
  simp only [Data.reindex,Lift.reindex,Syn.subst_subst,e,Syn.subst_id]

private theorem change_row {W W' M M' b b' h h' : PTm n}
    (g : Γ ⊢[PRAAx] W ≐ W') (m : Γ ⊢[PRAAx] M ≐ M')
    (d : Γ ⊢[PRAAx] b ≐ b') (e : Γ ⊢[PRAAx] h ≐ h')
    (ok : Γ ⊢[PRAAx] rowAdmissible D Y N W M b h) :
    Γ ⊢[PRAAx] rowAdmissible D Y N W' M' b' h' := by
  have p0 : Γ ⊢[PRAAx] rowAdmissible D Y N W' M b h := by
    refine eqSubst1_of_eq (rowAdmissible (D.reindex (fun i => var i.succ))
      (Y.reindex (fun i => var i.succ)) (Syn.shift N) (var 0) (Syn.shift M) (Syn.shift b) (Syn.shift h)) ?_ ?_ g ok
    all_goals simp only [inst_rowAdmissible,Syn.subst_inst_shift,Syn.inst_zero,Syn.subst_var]
  have p1 : Γ ⊢[PRAAx] rowAdmissible D Y N W' M' b h := by
    refine eqSubst1_of_eq (rowAdmissible (D.reindex (fun i => var i.succ))
      (Y.reindex (fun i => var i.succ)) (Syn.shift N) (Syn.shift W') (var 0) (Syn.shift b) (Syn.shift h)) ?_ ?_ m p0
    all_goals simp only [inst_rowAdmissible,Syn.subst_inst_shift,Syn.inst_zero,Syn.subst_var]
  have p2 : Γ ⊢[PRAAx] rowAdmissible D Y N W' M' b' h := by
    refine eqSubst1_of_eq (rowAdmissible (D.reindex (fun i => var i.succ))
      (Y.reindex (fun i => var i.succ)) (Syn.shift N) (Syn.shift W') (Syn.shift M') (var 0) (Syn.shift h)) ?_ ?_ d p1
    all_goals simp only [inst_rowAdmissible,Syn.subst_inst_shift,Syn.inst_zero,Syn.subst_var]
  have p3 : Γ ⊢[PRAAx] rowAdmissible D Y N W' M' b' h' := by
    refine eqSubst1_of_eq (rowAdmissible (D.reindex (fun i => var i.succ))
      (Y.reindex (fun i => var i.succ)) (Syn.shift N) (Syn.shift W') (Syn.shift M') (Syn.shift b') (var 0)) ?_ ?_ e p2
    all_goals simp only [inst_rowAdmissible,Syn.subst_inst_shift,Syn.inst_zero,Syn.subst_var]
  exact p3

theorem admissible_at_source (s : Γ ⊢[PRAAx] OrbitMap.shared C F x y)
    (ok : Γ ⊢[PRAAx] admissible D Y (inst1 C.metric y) (inst1 C.level y)
      (N*inst1 F.degree y) (inst1 C.dimension y) N (inst1 F.degree y)) :
    Γ ⊢[PRAAx] admissible D Y (inst1 C.metric x) (inst1 C.level x)
      (N*inst1 F.degree x) (inst1 C.dimension x) N (inst1 F.degree x) := by
  unfold OrbitMap.shared at s
  ipra_rcases s as ⟨deg,dim,g,m,_⟩
  exact change_row (D := D) (Y := Y) (N := N) g m dim deg ok

#print axioms admissible_at_source

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
