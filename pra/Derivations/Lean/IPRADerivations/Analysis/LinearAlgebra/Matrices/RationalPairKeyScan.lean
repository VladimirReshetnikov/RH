import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairKeyLabels
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairContributions

/-! # Compare keys at retained rows of either pair scan -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.KeyLabels

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data count row col out)
open PairScan (payload retained contribution)
open PairData (required subst_required)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {mix : Bool} {K W X g : PTm 2} {M B H s y v x w : PTm n}

theorem retained_labels
    (hw : Γ ⊢[PRAAx] lt w (count (PairScan.filter mix (tag K W) X g) M B
      (payload H s (pairT B y) y v x))) :
    let F := PairScan.filter mix (tag K W) X g
    let a := data M B (payload H s (pairT B y) y v x)
    let b := pairT (inst2 (out F) w a) y
    let i := inst2 (row F) w a
    let j := inst2 (col F) w a
    Γ ⊢[PRAAx] lt i B ⋏ lt j B ⋏ required mix (label K W B b i) (label K W B b j) := by
  intro F a b i j
  have r := (retained hw).andE₂
  refine .andI r.andE₁ (.andI r.andE₂.andE₁ ?_)
  have t := r.andE₂.andE₂.andE₂.andE₁
  ipra_rw [tag_at,tag_at] at t using [subst_required]
  exact t

theorem retained_mixed
    (hw : Γ ⊢[PRAAx] lt w (count (PairScan.filter true (tag K W) X g) M B
      (payload H s (pairT B y) y v x))) :
    let F := PairScan.filter true (tag K W) X g
    let a := data M B (payload H s (pairT B y) y v x)
    let L := fun P => contribution P F (row F) w a y
    let R := fun P => contribution P F (col F) w a y
    Γ ⊢[PRAAx] L K ≐ R K ⟶ (L W ≐ zero ⋎ R W ≐ zero) :=
  .impI (mixed (retained_labels hw).andE₂.andE₂.wk Prf.hyp0)

theorem retained_diagonal
    (hw : Γ ⊢[PRAAx] lt w (count (PairScan.filter false (tag K W) X g) M B
      (payload H s (pairT B y) y v x))) :
    let F := PairScan.filter false (tag K W) X g
    let a := data M B (payload H s (pairT B y) y v x)
    let L := fun P => contribution P F (row F) w a y
    let R := fun P => contribution P F (col F) w a y
    Γ ⊢[PRAAx] neg (L W ≐ zero) ⋏ neg (R W ≐ zero) ⋏ (L K ≐ R K) := by
  have r := retained_labels hw
  exact diagonal r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂

#print axioms retained_mixed
#print axioms retained_diagonal

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.KeyLabels
