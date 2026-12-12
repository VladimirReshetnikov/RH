import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTriangularBasis

/-! A certificate stores a length and a list of pairs. Pair k contains
a partial change of basis and the next triangular factor. The factors
may have arbitrary Gaussian rational entries off the diagonal, so
the proof does not require an integral isometry with a diagonal form. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qmul_congr)
open GaussianRationalConjugation (point_congr point_one)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_canonical)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborTriangularBasis (triangular subst_triangular determinant)
open SpreadNeighborTraceForm (pull)

variable {n : ℕ} {Γ : List (Fm PTm n)} {e k N : PTm n}

def current (e k : PTm n) := fstT (entry (sndT e) k)
def step (e k : PTm n) := sndT (entry (sndT e) k)
def matrix (e : PTm n) := current e (fstT e)

def transition (e k N : PTm n) :=
  triangular (step e k) N ⋏
    same (current e (succ k)) (rightMap (current e k) (step e k) N N N) N N

def chain (e N : PTm n) := triangular (current e zero) N ⋏
  Fm.all (lt (var 0) (fstT (Syn.shift e)) ⟶ transition (Syn.shift e) (var 0) (Syn.shift N))

ipra_subst current [subst_entry]
ipra_subst step [subst_entry]
ipra_subst matrix [subst_current]
ipra_subst transition [subst_triangular,subst_step,subst_current,subst_same,subst_rightMap]
ipra_subst chain [Syn.subst_shift,Syn.shift_subst,subst_triangular,subst_current,subst_transition]

theorem at_step (u : Γ ⊢[PRAAx] chain e N) (hk : Γ ⊢[PRAAx] lt k (fstT e)) :
    Γ ⊢[PRAAx] transition e k N := by
  ipra_elim u.andE₂ at k with [hk] using [subst_transition]

theorem partial_det (u : Γ ⊢[PRAAx] chain e N) (hk : Γ ⊢[PRAAx] le k (fstT e)) :
    Γ ⊢[PRAAx] scalarDet (current e k) N ≐ qone := by
  ipra_induct_upto k (trivial) using [subst_scalarDet,subst_current,subst_qone]
  · exact determinant u.andE₁
  · ipra_step [ih,hj] with [u,hk] using [subst_scalarDet,subst_current,subst_qone,subst_chain]
    have f := at_step u (le_trans hj hk)
    exact (SpreadNeighborDeterminantPull.congr f.andE₂).eqTrans
      ((SpreadNeighborDeterminantPull.product _ _ _).eqTrans
        ((qmul_congr ih (determinant f.andE₁)).eqTrans (qmul_one_right _ qone_canonical)))

theorem preserves (T : PTm n) (u : Γ ⊢[PRAAx] chain e N) :
    Γ ⊢[PRAAx] scalarDet (pull T (matrix e) N) N ≐ scalarDet T N := by
  have a := partial_det u (le_refl _)
  have b := (SpreadNeighborDeterminantPull.star _ _).eqTrans ((point_congr a).eqTrans point_one)
  have d := qmul_one_right (Γ := Γ) (scalarDet T N) (scalar_det_canonical _ _)
  exact (SpreadNeighborDeterminantPull.product _ _ _).eqTrans
    ((qmul_congr b ((SpreadNeighborDeterminantPull.product _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) a).eqTrans d))).eqTrans ((qmul_commutative _ _).eqTrans d))

#print axioms preserves

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume
