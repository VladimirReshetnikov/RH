import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentTags
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentAction
import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinatePairing
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMatrix

/-! # The table of vector and dual orbit values

A single table acts on both sorts of labels. The right branch strips
the tag before matrix multiplication and attaches the modulus and
dimension to the answer for the coordinate pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open ResiduePivot (matVec subst_matVec dualCode subst_dualCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M a b c : PTm n}

def state (q d M z : PTm n) := pairT q (pairT d (pairT M z))
def atRow (s j z : PTm n) := pairT s (pairT j z)
def valAt (R : PTm 2) (q d s j z v : PTm n) := matVec R q d v (atRow s j z)

ipra_subst state
ipra_subst atRow
ipra_subst valAt

private def branch (M c u v : PTm n) :=
  sg (monus M c)*u + monus one (sg (monus M c))*v

private theorem branch_left (u v : PTm n) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] branch M c u v ≐ u := by
  unfold branch
  ipra_rw* [Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hc),monus_self,one_mul,zero_mul,add_zero]

private theorem branch_right (u v : PTm n) (hc : Γ ⊢[PRAAx] le M c) :
    Γ ⊢[PRAAx] branch M c u v ≐ v := by
  unfold branch le at *
  ipra_rw* [hc,sg_zero,monus_zero,one_mul,zero_mul,zero_add] using [sg]

private def output (A B : PTm 2) (s j z q d M c : PTm n) :=
  branch M c (valAt A q d s j z c)
    (dualCode q d (valAt B q d s j z (monus c (pred M))))

ipra_subst output [branch,sg]

def table (A B : PTm 2) : PTm 2 :=
  let r := var (n := 2) 1
  let c := fstT (sndT r)
  let w := sndT (sndT r)
  let dz := sndT w
  let mz := sndT dz
  output A B (var 0) (fstT r) (sndT mz) (fstT w) (fstT dz) (fstT mz) c

private theorem table_at (A B : PTm 2) (s j z q d M c : PTm n) :
    Γ ⊢[PRAAx] inst2 (table A B) s (pairT j (pairT c (state q d M z))) ≐ output A B s j z q d M c := by
  ipra_eval [table,state,subst_output]

theorem table_left (A B : PTm 2) (s j z q d : PTm n) (hc : Γ ⊢[PRAAx] lt c M) :
    Γ ⊢[PRAAx] inst2 (table A B) s (pairT j (pairT c (state q d M z))) ≐ valAt A q d s j z c :=
  (table_at _ _ _ _ _ _ _ _ _).eqTrans (branch_left _ _ hc)

theorem table_right (A B : PTm 2) (s j z q d : PTm n) (hc : Γ ⊢[PRAAx] le M c) :
    Γ ⊢[PRAAx] inst2 (table A B) s (pairT j (pairT c (state q d M z))) ≐
      dualCode q d (valAt B q d s j z (monus c (pred M))) :=
  (table_at _ _ _ _ _ _ _ _ _).eqTrans (branch_right _ _ hc)

theorem orbit_left (A B : PTm 2) (s j z q d t k b : PTm n)
    (ha : Γ ⊢[PRAAx] lt a M) (pos : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] inst2 (orbit (table A B) primal) s (request a b k j M (state q d M z) t) ≐
      valAt A q d s j z a := by
  refine (orbit_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [primal_at] using [subst_action]
  exact (action_live _ _ _ _ pos).eqTrans (table_left A B s j z q d ha)

theorem orbit_right (A B : PTm 2) (s j z q d t k a : PTm n)
    (hb : Γ ⊢[PRAAx] lt b M) (pos : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] inst2 (orbit (table A B) dual) s (request a b k j M (state q d M z) t) ≐
      dualCode q d (valAt B q d s j z b) := by
  have hm := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hb)
  have e : Γ ⊢[PRAAx] pred M + one ≐ M := by
    exact (add_succ _ _).eqTrans ((congrSucc (add_zero _)).eqTrans hm.eqSymm)
  have bound := le_congr e (.eqRefl _) (add_le_add_left (pred M) pos)
  refine (orbit_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [dual_at] using [subst_action]
  unfold dualIndex
  ipra_rw [Common.sg_of_one_le pos,one_mul] using [subst_action]
  refine (action_live _ _ _ _ (le_trans pos (le_add_left _ _))).eqTrans ?_
  refine (table_right A B s j z q d bound).eqTrans ?_
  ipra_rw [add_monus'] using [subst_dualCode,subst_valAt]

theorem orbit_left_zero (A B : PTm 2) (s j z q d t k b M : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbit (table A B) primal) s (request zero b k j M (state q d M z) t) ≐ zero :=
  (orbit_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (action_vacant _ _ _ _ (primal_at zero _ _ _ _ _ _))

theorem orbit_right_zero (A B : PTm 2) (s j z q d t k a M : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbit (table A B) dual) s (request a zero k j M (state q d M z) t) ≐ zero := by
  have e : Γ ⊢[PRAAx] dualIndex M zero ≐ zero := (congrMul sg_zero (.eqRefl _)).eqTrans (zero_mul _)
  exact (orbit_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (action_vacant _ _ _ _ ((dual_at _ zero _ _ _ _ _).eqTrans e))

#print axioms orbit_left
#print axioms orbit_right
#print axioms orbit_left_zero
#print axioms orbit_right_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
