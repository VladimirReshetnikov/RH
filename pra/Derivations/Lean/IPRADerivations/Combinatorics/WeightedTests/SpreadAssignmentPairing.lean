import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentRows
import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixKernel
import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinateOrbit

/-! # Read the ambient matrix pairing, including both zero axes -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dualCode subst_dualCode pairing pairing_at dot dot_zero subst_dot
  digit_ext subst_digit matVec_lt matVec_at dualReading subst_dualReading)
open LeanProofs.IPRA.Foundations.RadixInsert (digit_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d M x y : PTm n}

theorem val_zero (R : PTm 2) (d s j z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] valAt R q d s j z zero ≐ zero := by
  refine digit_ext hq (matVec_lt _ _ _ _ hq) (pw_one_le hq d) ?_
  ipra_enter [hi] with [hq] using [subst_digit,ResiduePivot.subst_matVec,subst_atRow]
  refine (matVec_at R _ _ hq hi).eqTrans ?_
  ipra_rw [dot_zero,rem_zero,digit_zero]

theorem pairing_zero (i : PTm n) : Γ ⊢[PRAAx] inst2 pairing i zero ≐ zero := by
  have e : Γ ⊢[PRAAx] zero ≐ dualCode zero zero zero := by
    unfold dualCode pairT
    ipra_ring
  refine (congrInst2 pairing (.eqRefl _) e).eqTrans ((pairing_at _ _ _ _).eqTrans ?_)
  ipra_rw [dot_zero,rem_zero]

theorem live_readings (A B : PTm 2) (s j z d t k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] lt x M) (hy : Γ ⊢[PRAAx] lt y M)
    (px : Γ ⊢[PRAAx] le one x) (py : Γ ⊢[PRAAx] le one y) :
    let r := request x y k j M (state q d M z) t
    Γ ⊢[PRAAx] lt (inst2 (orbit (table A B) primal) s r) (pw q d) ⋏
      dualReading q d (inst2 (orbit (table A B) dual) s r) := by
  intro r
  unfold r
  ipra_rw [orbit_left A B s j z q d t k y hx px,orbit_right A B s j z q d t k x hy py]
    using [subst_dualReading]
  refine .andI (matVec_lt _ _ _ _ hq) ?_
  unfold dualReading
  have e : Γ ⊢[PRAAx] fstT (dualCode q d (valAt B q d s j z y)) ≐ valAt B q d s j z y :=
    fst_pair _ _
  ipra_rw [e] using [subst_dualCode]
  exact .andI (.eqRefl _) (matVec_lt _ _ _ _ hq)

theorem pair_value (A B : PTm 2) (g h j z d t k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hx : Γ ⊢[PRAAx] lt x M) (hy : Γ ⊢[PRAAx] lt y M) :
    let r := request x y k j M (state q d M z) t
    Γ ⊢[PRAAx] inst2 pairing (inst2 (orbit (table A B) primal) g r)
      (inst2 (orbit (table A B) dual) h r) ≐
      rem (dot q d (valAt A q d g j z x) (valAt B q d h j z y)) q := by
  intro r
  unfold r
  ipra_rcases lt_or_le zero y as py | zy with [hq,hx,hy]
  · ipra_rw [orbit_right A B h j z q d t k x hy py,pairing_at] using [subst_inst2]
    ipra_rcases lt_or_le zero x as px | zx with [hq,hx]
    · ipra_rw [orbit_left A B g j z q d t k y hx px] using [subst_dot]
    · ipra_rw [le_antisymm zx (zero_le _),orbit_left_zero,val_zero A _ _ _ _ hq]
        using [subst_valAt,subst_dot,subst_inst2,subst_request]
  · ipra_rw [le_antisymm zy (zero_le _),orbit_right_zero,pairing_zero,val_zero B _ _ _ _ hq,
      dot_zero,rem_zero] using [subst_valAt,subst_dot,subst_inst2,subst_request]

#print axioms pair_value
#print axioms live_readings

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
