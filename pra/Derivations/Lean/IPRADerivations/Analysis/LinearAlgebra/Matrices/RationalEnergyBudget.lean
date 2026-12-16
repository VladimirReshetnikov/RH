import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # A one-sided trace budget for greedy selection

For each orthogonal projector of rank at most k, at most k plus
s / b^6 of the source energy lies on that projector. This is the
part of the near-isometry estimate used to bound a greedy gain. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matSub subst_matSub subst_matTrace matTrace_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMetricTraceInequalities (orthProjector subst_orthProjector selfAdjoint subst_selfAdjoint
  selfAdjoint_id rectMetricAdjoint subst_rectMetricAdjoint matrix_greedy_energy_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atRank (H A s b k : PTm n) :=
  Fm.all (orthProjector (Syn.shift H) (var 0) (Syn.shift s) ⟶
    rationalLE (matTrace (var 0) (Syn.shift s)) (natCode (Syn.shift k)) ⟶
    rationalLE (multiply (natCode (pw (Syn.shift b) (num 6)))
      (matTrace (matMul (var 0) (Syn.shift A) (Syn.shift s) (Syn.shift s) (Syn.shift s)) (Syn.shift s)))
      (natCode (pw (Syn.shift b) (num 6) * Syn.shift k + Syn.shift s)))

ipra_subst atRank [Syn.shift_subst,Syn.subst_shift]

def energyBudget (H A s b : PTm n) :=
  Fm.all (le (var 0) (Syn.shift s) ⟶
    atRank (Syn.shift H) (Syn.shift A) (Syn.shift s) (Syn.shift b) (var 0))

ipra_subst energyBudget [Syn.shift_subst,Syn.subst_shift]

def nearIdentity (A s b : PTm n) :=
  let E := matSub A (identityMat s) s s
  rationalLE (multiply (natCode (pw b (num 12))) (matTrace (matMul E E s s s) s)) (natCode s)

ipra_subst nearIdentity [subst_rationalLE,subst_multiply,subst_natCode,subst_matTrace,
  subst_matMul,subst_matSub,subst_identityMat,subst_ap2]

theorem energy_at {H A C s b k : PTm n}
    (h : Γ ⊢[PRAAx] energyBudget H A s b) (hk : Γ ⊢[PRAAx] le k s)
    (pr : Γ ⊢[PRAAx] orthProjector H C s)
    (tr : Γ ⊢[PRAAx] rationalLE (matTrace C s) (natCode k)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 6))) (matTrace (matMul C A s s s) s))
      (natCode (pw b (num 6) * k + s)) := by
  have r : Γ ⊢[PRAAx] atRank H A s b k := by
    ipra_elim h at k with [hk] using [energyBudget,subst_atRank]
  ipra_elim r at C with [pr,tr] using [atRank,subst_orthProjector,subst_rationalLE,subst_matTrace,
    subst_matMul,subst_natCode,subst_multiply,subst_ap2]

theorem budget_of_near {H A s b : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric H s) (pos : Γ ⊢[PRAAx] positivePivots H s)
    (sa : Γ ⊢[PRAAx] selfAdjoint H A s) (hb : Γ ⊢[PRAAx] le one b)
    (near : Γ ⊢[PRAAx] nearIdentity A s b) :
    Γ ⊢[PRAAx] energyBudget H A s b := by
  unfold energyBudget atRank
  ipra_enter [hk,pr,tr] with [sym,pos,sa,hb,near] using
    [subst_symmetric,subst_positivePivots,subst_selfAdjoint,subst_nearIdentity,
      subst_orthProjector,subst_rationalLE,subst_matTrace,subst_matMul,subst_natCode,subst_multiply,subst_ap2]
  exact matrix_greedy_energy_upper _ _ _ _ _ _ _ _ sym pos sa pr
    (.andI (matMul_id_left (identityMat _) _ _) (selfAdjoint_id _ _))
    (matMul_id_right _ _ _) hb hk tr near

#print axioms budget_of_near

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
