import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentWitness

/-! # Intersection of two lists of matrix values

Compare the values at the origin and at the sample over all pairs
of labels. The first label must be nonzero. A fixed nonzero label
contributes on the diagonal of this sum. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A : PTm 2} {q d M s j z v w : PTm n}

def meetData (q d M s j z : PTm n) := pairT M (pairT (pairT q d) (atRow s j z))

def meetCell (A : PTm 2) : PTm 2 :=
  let v := fstT (var 1)
  let t := sndT (sndT (var 1))
  let q := fstT (fstT t)
  let d := sndT (fstT t)
  let s := fstT (sndT t)
  let jz := sndT (sndT t)
  sg v * eqb (valAt A q d zero (fstT jz) (sndT jz) v)
    (valAt A q d s (fstT jz) (sndT jz) (var 0))

def meetRow (A : PTm 2) : PTm 2 :=
  ap2 (sumF (meetCell A)) (fstT (var 1)) (pairT (var 0) (var 1))

def meet (A : PTm 2) (q d M s j z : PTm n) :=
  sg (ap2 (sumF (meetRow A)) M (meetData q d M s j z))

ipra_subst meetData
ipra_subst meet [sg]

theorem meetCell_at (A : PTm 2) (q d M s j z v w : PTm n) :
    Γ ⊢[PRAAx] inst2 (meetCell A) w (pairT v (meetData q d M s j z)) ≐
      sg v * eqb (valAt A q d zero j z v) (valAt A q d s j z w) := by
  ipra_eval [meetCell,meetData,atRow,subst_valAt,subst_eqb,sg]

theorem meetRow_at (A : PTm 2) (q d M s j z v : PTm n) :
    Γ ⊢[PRAAx] inst2 (meetRow A) v (meetData q d M s j z) ≐
      ap2 (sumF (meetCell A)) M (pairT v (meetData q d M s j z)) := by
  ipra_eval [meetRow,meetData,atRow]

theorem meet_of_pair (hv0 : Γ ⊢[PRAAx] le one v) (hv : Γ ⊢[PRAAx] lt v M)
    (hw : Γ ⊢[PRAAx] lt w M)
    (e : Γ ⊢[PRAAx] valAt A q d s j z w ≐ valAt A q d zero j z v) :
    Γ ⊢[PRAAx] le one (meet A q d M s j z) := by
  have cell := (meetCell_at A q d M s j z v w).eqTrans
    ((congrMul (Common.sg_of_one_le hv0) (eqb_of_eq e.eqSymm)).eqTrans (one_mul _))
  have row := le_congr cell (meetRow_at A q d M s j z v).eqSymm (sum_term_le _ hw)
  have total := le_trans row (sum_term_le _ hv)
  exact le_congr (.eqRefl _) (Common.sg_of_one_le total).eqSymm (le_refl _)

theorem meet_of_fixed (h : Γ ⊢[PRAAx] fixedValue A q d M s j z v) :
    Γ ⊢[PRAAx] le one (meet A q d M s j z) :=
  meet_of_pair h.andE₁ h.andE₂.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

theorem meet_le_one (A : PTm 2) (q d M s j z : PTm n) :
    Γ ⊢[PRAAx] le (meet A q d M s j z) one :=
  Common.sg_le_one _

#print axioms meet_of_pair
#print axioms meet_of_fixed

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
