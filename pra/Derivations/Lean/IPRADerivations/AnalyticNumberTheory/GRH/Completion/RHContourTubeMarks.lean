import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTubeZone
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourChartPoles

/-! A fixed spacing for the contour, paid by a bound on the
number of listed roots. The pole at 1/2 + 1/(128 T) stays at least
one mesh interval to the left of every available abscissa. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTubeMarks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalL1 (rawDen)
open RHContourChartPoles (pole coordinates)
open RHContourTube (outside guarded)
open RHContourTubeZone (cover guards)
open TubeMarksSearch (tubeLeftSide tubeHeightSide left_side_range height_side_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def C (T : PTm n) := num 8*(two*(two*(two*T)))+one
def E (T : PTm n) := num 16*(two*(two*(two*T)))
def S (T M : PTm n) := E T*succ M
def base (T M : PTm n) := (C T+one)*succ M
def X (J T M W : PTm n) := tubeLeftSide J (S T M) (base T M) one W
def U (J T M W : PTm n) := tubeHeightSide (S T M) (S T M*(J+num 4)) one W

theorem scale (T M : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (num 32) (S T M) :=
  le_trans (by ipra_le! with [hT] using [E]) (ContourJoinTwoLists.refinement_ge _ _ (by ipra_pos))

/-- The chosen abscissa is inside the zero-exclusion report, and
no further right than the cut used for the positive count. -/
theorem horizontal (J T M W : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hW : Γ ⊢[PRAAx] le (length W) M) :
    let s := S T M
    let x := X J T M W
    Γ ⊢[PRAAx] le one x ⋏ le s (two*x) ⋏ le (num 4*x) (num 3*s) ⋏
      le ((num 16*(two*T))*x) ((num 8*(two*T)+one)*s) ⋏
      le ((num 8*(two*(two*T))+one)*s) ((num 16*(two*(two*T)))*x) := by
  intro s x
  ipra_rcases left_side_range (Γ := Γ) J s (base T M) one W as ⟨lo,hi⟩
  change Γ ⊢[PRAAx] le (base T M) x at lo
  change Γ ⊢[PRAAx] le x (base T M+(one+one)*length W) at hi
  have slack := mul_le_mul_right (succ M) hT
  have top : Γ ⊢[PRAAx] le x ((C T+num 3)*succ M) := by
    ipra_le! with [hi,hW] using [base]
  refine .andI (le_trans (by ipra_pos using [base,C]) lo) (.andI ?_ (.andI ?_ (.andI ?_ ?_)))
  · ipra_le! with [lo] using [s,S,E,base,C]
  · ipra_le! with [top,slack] using [s,S,E,C]
  · ipra_le! with [mul_le_mul_left T top] using [s,S,E,C]
  · ipra_le! with [mul_le_mul_left T lo] using [s,S,E,base,C]

theorem vertical (J T M W : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hW : Γ ⊢[PRAAx] le (length W) M) :
    Γ ⊢[PRAAx] le (S T M*(J+num 4)) (U J T M W) ⋏ le (U J T M W) (S T M*(J+num 5)) := by
  ipra_rcases height_side_range (Γ := Γ) (S T M) (S T M*(J+num 4)) one W as ⟨lo,hi⟩
  have slack := mul_le_mul_right (succ M) hT
  exact .andI lo (by ipra_le! with [hi,slack,hW] using [S,E,U])

theorem paid (J T M W : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le one (E T) ⋏ le (E T) (S T M) ⋏ le (S T M*(C T+one)) (X J T M W*E T) := by
  have hE : Γ ⊢[PRAAx] le one (E T) := by ipra_pos with [hT] using [E]
  have lo := (left_side_range (Γ := Γ) J (S T M) (base T M) one W).andE₁
  exact .andI hE (.andI (ContourJoinTwoLists.refinement_ge _ _ (by ipra_pos))
    (le_congr (by unfold base S; ipra_ring) (.eqRefl _) (mul_le_mul_right _ lo)))

theorem pole_gap (J T M W : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] outside J (S T M) (X J T M W) (U J T M W) (pole J (C T) (E T)) := by
  let r := pole J (C T) (E T)
  ipra_rcases paid J T M W hT as ⟨hE,hS,gap⟩
  have eq := (coordinates J (C T) (E T) r hE (.eqRefl _)).andE₁
  refine .orI₁ (.orI₁ (Common.mul_cancel_le hE ?_))
  ipra_le! with [congrMul (.eqRefl (S T M)) eq,mul_le_mul_right (rawDen r) hS,
    mul_le_mul_right (rawDen r) gap] using [r]

theorem of_cover (J T M W R : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hW : Γ ⊢[PRAAx] le (length W) M)
    (inc : Γ ⊢[PRAAx] cover J (S T M) W R) :
    Γ ⊢[PRAAx] guarded J (S T M) (X J T M W) (U J T M W) R :=
  guards _ _ _ _ _ _ (scale T M hT) (horizontal J T M W hT hW).andE₂.andE₁
    (vertical J T M W hT hW).andE₂ inc

#print axioms horizontal
#print axioms vertical
#print axioms pole_gap
#print axioms of_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTubeMarks
