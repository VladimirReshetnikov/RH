import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurCutoff
import IPRADerivations.Combinatorics.WeightedTests.SpreadReciprocalWeights

/-! # A common positive denominator for the frame shares

The divisor at a row is the total cutoff on its coset, address and
frame, replaced by one when the total is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def groupData (N z a h v : PTm n) := pairT N (pairT z (pairT a (pairT h v)))

ipra_subst groupData

def groupAmount (tag addr frame V : PTm 2) (i N z a h v : PTm n) :=
  positive (portion tag addr frame V N (inst2 tag i z) (inst2 addr i a) (inst2 frame i h) z a h v)

ipra_subst groupAmount [subst_positive,subst_portion]

def groupDivisor (tag addr frame V : PTm 2) : PTm 2 :=
  let i := var (n := 2) 0
  let N := fstT (var 1)
  let u := sndT (var 1)
  let z := fstT u
  let a := fstT (sndT u)
  let h := fstT (sndT (sndT u))
  let v := sndT (sndT (sndT u))
  groupAmount tag addr frame V i N z a h v

theorem groupDivisor_at (tag addr frame V : PTm 2) (i N z a h v : PTm n) :
    Γ ⊢[PRAAx] inst2 (groupDivisor tag addr frame V) i (groupData N z a h v) ≐
      positive (portion tag addr frame V N (inst2 tag i z) (inst2 addr i a) (inst2 frame i h) z a h v) := by
  ipra_eval [groupDivisor,groupData,subst_groupAmount]

def shareDen (tag addr frame V : PTm 2) (N z a h v : PTm n) :=
  denominator (groupDivisor tag addr frame V) N (groupData N z a h v)

ipra_subst shareDen [subst_denominator,subst_groupData]

theorem shareDen_pos (tag addr frame V : PTm 2) (N z a h v : PTm n) :
    Γ ⊢[PRAAx] le one (shareDen tag addr frame V N z a h v) := by
  apply denominator_pos
  ipra_enter [_hi] using [subst_groupData]
  ipra_rw [groupDivisor_at]
  exact one_le_positive _

#print axioms groupDivisor_at
#print axioms shareDen_pos

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
