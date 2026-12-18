import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIsometricCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitWeights

/-! # Orbit sums in an isometrically embedded space

Only agreement on the embedded space is needed. The ambient action
may have more rows and a different program for its matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricTraceInequalities (rectMetricAdjoint rectMetricAdjoint_mul
  rectMetricAdjoint_congr_matEq hsInner_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H K J A B X Y m r s : PTm n}

open RationalFiniteSum (sum_ext termwiseEq subst_term)
open RationalDivision (rationalEq_of_eq)
open RationalArgmin (subst_rationalEq)
variable {U V : PTm 2} {N y z g v b : PTm n}

def intertwines (U V : PTm 2) (J N m r y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (Syn.shift J) (inst2 U (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift r) (Syn.shift r))
      (matMul (inst2 V (var 0) (Syn.shift z)) (Syn.shift J) (Syn.shift m) (Syn.shift m) (Syn.shift r))
      (Syn.shift m) (Syn.shift r))

ipra_subst intertwines [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_inst2]

theorem intertwines_at (h : Γ ⊢[PRAAx] intertwines U V J N m r y z) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] matEq (matMul J (inst2 U g y) m r r) (matMul (inst2 V g z) J m m r) m r := by
  unfold intertwines at h
  ipra_elim h at g with [hg] using [subst_matEq,subst_matMul,subst_inst2]

variable (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ks : Γ ⊢[PRAAx] symmetric K r) (kp : Γ ⊢[PRAAx] positivePivots K r)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (gram : Γ ⊢[PRAAx] matEq (metricGram G J m r) K r r)
    (a : Γ ⊢[PRAAx] matEq (matMul J A m r s) B m s)
    (comm : Γ ⊢[PRAAx] intertwines U V J N m r y z)

include gs gp ks kp hs hp gram a comm

theorem orbitSum_of_embedding :
    Γ ⊢[PRAAx] orbitSum V G H B N m s z ≐ orbitSum U K H A N r s y := by
  refine sum_ext (orbitTerm V) (orbitTerm U) N _ _ ?_
  unfold termwiseEq
  ipra_enter [hg] with [gs,gp,ks,kp,hs,hp,gram,a,comm] using [subst_symmetric,subst_positivePivots,
    subst_matEq,subst_matMul,subst_metricGram,subst_intertwines,subst_orbitData,subst_rationalEq,subst_term]
  exact rationalEq_of_eq (orbit_term_of_embedding U V _ _ _ gs gp ks kp hs hp gram a
    (intertwines_at comm hg))

theorem singleBound_of_embedding (ambient : Γ ⊢[PRAAx] singleBound V G H B N m s v b z) :
    Γ ⊢[PRAAx] singleBound U K H A N r s v b y := by
  unfold singleBound at ambient ⊢
  ipra_rw [← orbitSum_of_embedding gs gp ks kp hs hp gram a comm]
    using [RationalArgmin.subst_rationalLE,RationalArithmetic.subst_multiply]
  exact ambient

#print axioms orbitSum_of_embedding
#print axioms singleBound_of_embedding

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
