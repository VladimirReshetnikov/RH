import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTube

/-! Choose the left and horizontal sides using only a list covering
the roots in a fixed enlarged box. The right side stays at 2 and
needs a separate clearance estimate for the roots of this box. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTubeZone

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalL1 (rawDen)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RHContourTube (outside clear guarded)
open TubeMarksNodes (tubeAway)
open TubeMarksSearch (leftTube bottomTube topTube rightTube tubeLeftSide tubeHeightSide tube_mark)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- 15/32 ≤ Re ≤ 65/32 and |Im| ≤ J+6. -/
def zone (J r : PTm n) : Fm PTm n :=
  let D := rawDen r
  le (num 15*D+num 32*realNegative r) (num 32*realPositive J r) ⋏
  le (num 32*realPositive J r) (num 65*D+num 32*realNegative r) ⋏
  le (imagNegative r) ((J+num 6)*D+imagPositive r) ⋏
  le (imagPositive r) ((J+num 6)*D+imagNegative r)

ipra_subst zone

def listed (W r : PTm n) : Fm PTm n :=
  .ex (lt (var 0) (length (Syn.shift W)) ⋏ entry (Syn.shift W) (var 0) ≐ Syn.shift r)
ipra_subst listed [Syn.shift_subst,Syn.subst_shift]

def includeRoot (J S W r : PTm n) : Fm PTm n :=
  zone J r ⟶ rightTube J S one r ⋏ listed W r
ipra_subst includeRoot

def cover (J S W R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    includeRoot (Syn.shift J) (Syn.shift S) (Syn.shift W) (entry (Syn.shift R) (var 0)))
ipra_subst cover [Syn.shift_subst,Syn.subst_shift]

theorem locate (J S X U r : PTm n)
    (hS : Γ ⊢[PRAAx] le (num 32) S) (left : Γ ⊢[PRAAx] le S (two*X))
    (high : Γ ⊢[PRAAx] le U (S*(J+num 5))) :
    Γ ⊢[PRAAx] outside J S X U r ⋎ zone J r := by
  let D := rawDen r
  let a := realPositive J r
  let b := realNegative r
  let c := imagPositive r
  let d := imagNegative r
  have h : Γ ⊢[PRAAx] le one (num 32 : PTm n) := by ipra_pos
  have slack := mul_le_mul_right D hS
  have low := mul_le_mul_right D left
  have top := mul_le_mul_right D high
  have slack' := mul_le_mul_right D (le_trans h hS)
  ipra_cases lt_or_le (num 32*a) (num 15*D+num 32*b) as [l,ge] with [slack,low,top,slack',h]
  · apply Prf.orI₁
    exact .orI₁ (.orI₁ (Common.mul_cancel_le h
      (by ipra_le! with [slack,low,mul_le_mul_left S (le_of_lt l)] using [a,b,D])))
  ipra_cases lt_or_le (num 65*D+num 32*b) (num 32*a) as [rgt,leq] with [slack,top,slack',h,ge]
  · apply Prf.orI₁
    exact .orI₁ (.orI₂ (Common.mul_cancel_le h
      (by ipra_le! with [slack,mul_le_mul_left S (le_of_lt rgt)] using [a,b,D])))
  ipra_cases lt_or_le ((J+num 6)*D+c) d as [bot,above] with [top,slack',ge,leq]
  · apply Prf.orI₁
    exact .orI₂ (.orI₁ (by ipra_le! with [top,slack',mul_le_mul_left S (le_of_lt bot)] using [c,d,D]))
  ipra_cases lt_or_le ((J+num 6)*D+d) c as [up,below] with [top,slack',ge,leq,above]
  · apply Prf.orI₁
    exact .orI₂ (.orI₂ (by ipra_le! with [top,slack',mul_le_mul_left S (le_of_lt up)] using [c,d,D]))
  exact .orI₂ (.andI ge (.andI leq (.andI above below)))

private theorem transfer {J S X U r r' : PTm n}
    (eq : Γ ⊢[PRAAx] r ≐ r') (right : Γ ⊢[PRAAx] rightTube J S one r')
    (h : Γ ⊢[PRAAx] leftTube J S X one r ⋏ bottomTube S U one r ⋏ topTube S U one r) :
    Γ ⊢[PRAAx] tubeAway J S X U one r' := by
  have h' : Γ ⊢[PRAAx] leftTube J S X one r' ⋏ bottomTube S U one r' ⋏ topTube S U one r' := by
    ipra_transport h with [eq]
  exact .andI h'.andE₁ (.andI right h'.andE₂)

theorem marked (J S L U W r : PTm n)
    (h : Γ ⊢[PRAAx] rightTube J S one r ⋏ listed W r) :
    Γ ⊢[PRAAx] tubeAway J S (tubeLeftSide J S L one W) (tubeHeightSide S U one W) one r := by
  ipra_rcases h as ⟨right,existsRoot⟩
  unfold listed at existsRoot
  ipra_obtain found := existsRoot with [right]
  ipra_scope i lift _
  have tubes := tube_mark (lift J) (lift S) (lift L) (lift U) one (lift W) i found.andE₁
  exact transfer found.andE₂ right tubes

theorem guards (J S L U W R : PTm n)
    (hS : Γ ⊢[PRAAx] le (num 32) S)
    (left : Γ ⊢[PRAAx] le S (two*tubeLeftSide J S L one W))
    (high : Γ ⊢[PRAAx] le (tubeHeightSide S U one W) (S*(J+num 5)))
    (h : Γ ⊢[PRAAx] cover J S W R) :
    Γ ⊢[PRAAx] guarded J S (tubeLeftSide J S L one W) (tubeHeightSide S U one W) R := by
  unfold guarded
  ipra_enter [hi] with [hS,left,high]
  have hit := h.allOpen.wk.impE hi
  exact .orE (locate _ _ _ _ _ hS left high) (.orI₁ Prf.hyp0)
    (.orI₂ (marked _ _ _ _ _ _ (hit.wk.impE Prf.hyp0)))

#print axioms locate
#print axioms marked
#print axioms guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTubeZone
