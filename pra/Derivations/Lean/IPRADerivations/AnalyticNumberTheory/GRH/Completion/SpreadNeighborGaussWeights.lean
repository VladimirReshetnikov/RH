import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussInterpolation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussFit

/-! The four scalar panel entries and two signed weights are explicit
programs. All pairs of residues meet the autocorrelation test. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborSeries (Panel)
open SpreadNeighborSeries.System (self cross pairValue tableFit matchesAt matchAt
  subst_matchesAt subst_matchAt)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def realBody (Q W : PTm 1) : PTm 2 := realIndex (inst1 Q (var 1)) (inst1 W (var 1)) (var 0)
def imagBody (Q W : PTm 1) : PTm 2 := imagIndex (inst1 Q (var 1)) (inst1 W (var 1)) (var 0)
def bias (W : PTm 1) : PTm 2 := two*inst1 W (var 1)
def weighted (W : PTm 1) (F : PTm 2) : PTm 2 := inst1 W (var 1)*inst2 F (var 0) (var 1)

def panel (Q W : PTm 1) : Panel := ⟨realBody Q W,bias W,imagBody Q W,bias W⟩
def positive (Q W : PTm 1) := weighted W (realBody Q W)
def negative (W : PTm 1) := weighted W (bias W)

theorem real_at (Q W : PTm 1) (i x : PTm n) :
    inst2 (realBody Q W) i x = realIndex (inst1 Q x) (inst1 W x) i := by
  change Syn.subst ![i,x] (realBody Q W) = _
  simp only [realBody,subst_realIndex,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem imag_at (Q W : PTm 1) (i x : PTm n) :
    inst2 (imagBody Q W) i x = imagIndex (inst1 Q x) (inst1 W x) i := by
  change Syn.subst ![i,x] (imagBody Q W) = _
  simp only [imagBody,subst_imagIndex,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem bias_at (W : PTm 1) (i x : PTm n) : inst2 (bias W) i x = two*inst1 W x := by
  change Syn.subst ![i,x] (bias W) = _
  simp only [bias,two,one,PTm.subst_succ,PTm.subst_zero,Matrix.cons_val_zero,PTm.subst_mul,subst_inst1,Syn.subst_var,Matrix.cons_val_one]

theorem weighted_at (W : PTm 1) (F : PTm 2) (i x : PTm n) :
    inst2 (weighted W F) i x = inst1 W x*inst2 F i x := by
  change Syn.subst ![i,x] (weighted W F) = _
  simp only [weighted,PTm.subst_mul,subst_inst1,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem fits (Q W : PTm 1) (x : PTm n) (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (hw : Γ ⊢[PRAAx] le one (inst1 W x)) :
    Γ ⊢[PRAAx] tableFit (panel Q W) (positive Q W) (negative W)
      (inst1 Q x) (num 11*inst1 W x) x := by
  unfold tableFit
  ipra_enter [ha] with [hq,hw] using [subst_matchesAt,subst_inst1]
  unfold matchesAt
  ipra_enter [hb] with [hq,hw,ha] using [subst_matchAt,subst_inst1]
  unfold matchAt self cross pairValue
  simp only [panel,positive,negative,weighted_at,real_at,imag_at,bias_at]
  exact compared _ _ _ _ hq hw ha hb

#print axioms fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
