import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingInterlacing
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrimCommon
import IPRADerivations.Combinatorics.OccupancyTransposeDrop

/-! # Recognizing short columns from interlaced row profiles

If the first p rows of the lower diagram fit in the following p rows
of the upper diagram at every place, each nonempty lower column of
height at most p is strictly shorter than its upper column. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (interlaced subst_interlaced transpose transpose_drop)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (quotient_at quotient_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingBlocks (diagram subst_diagram height_at columnHeight)
open TerminalFillingProductAction (subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M W N p x y i : PTm n} {f g : PTm 2}

def tightRows (f g : PTm 2) (p x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift p) ⟶
    le (inst2 g (var 0) (Syn.shift y)) (inst2 f (succ (var 0)) (Syn.shift x)))

def tightBlocks (f g : PTm 2) (M p x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    tightRows f g (Syn.shift p) (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift y)))

ipra_subst [tightRows,tightBlocks]

theorem tight_at (h : Γ ⊢[PRAAx] tightRows f g p x y) (hi : Γ ⊢[PRAAx] lt i p) :
    Γ ⊢[PRAAx] le (inst2 g i y) (inst2 f (succ i) x) := by
  ipra_elim h at i with [hi] using [tightRows,subst_inst2]

theorem short_column (c : PTm n) (size : Γ ⊢[PRAAx] lt p N)
    (h : Γ ⊢[PRAAx] interlaced f g N x y) (t : Γ ⊢[PRAAx] tightRows f g p x y) :
    let H := inst2 (transpose g) c (pairT N y)
    Γ ⊢[PRAAx] le one H ⟶ le H p ⟶ lt H (inst2 (transpose f) c (pairT N x)) := by
  intro H
  refine .impI (.impI (transpose_drop c h.wk.wk Prf.hyp1 (lt_of_le_of_lt Prf.hyp0 size.wk.wk) ?_))
  have e := Common.pos_of_one_le (Γ := le H p :: le one H :: Γ) (a := H) Prf.hyp1
  have a := tight_at t.wk.wk (lt_of_lt_of_le (Common.pred_lt e) Prf.hyp0)
  exact le_congr (.eqRefl _) (congrInst2 f e.eqSymm (.eqRefl _)) a

private theorem short_at_slot (size : Γ ⊢[PRAAx] lt p N)
    (h : Γ ⊢[PRAAx] interlacedBlocks f g M N x y) (t : Γ ⊢[PRAAx] tightBlocks f g M p x y)
    (hi : Γ ⊢[PRAAx] lt i (M*W)) :
    let H := columnHeight g i W N y
    Γ ⊢[PRAAx] le one H ⟶ le H p ⟶ lt H (columnHeight f i W N x) := by
  have hj := quotient_lt hi
  rw [quotient_at] at hj
  apply short_column (rem i W) size
  · ipra_elim h at (quo i W) with [hj] using [interlacedBlocks,subst_interlaced]
  · ipra_elim t at (quo i W) with [hj] using [tightBlocks,subst_tightRows]

theorem shortDrop_of_rows (W R S : PTm n) (size : Γ ⊢[PRAAx] lt p N)
    (h : Γ ⊢[PRAAx] interlacedBlocks f g M N x y) (t : Γ ⊢[PRAAx] tightBlocks f g M p x y) :
    Γ ⊢[PRAAx] shortDrop (diagram g M W N S y) (diagram f M W N R x) (M*W) p := by
  unfold shortDrop
  ipra_enter [hi] with [size,h,t] using [subst_interlacedBlocks,subst_tightBlocks,
    subst_height,subst_entry,subst_diagram]
  ipra_rw [height_at g _ _ _ hi,height_at f _ _ _ hi]
  exact short_at_slot size h t hi

#print axioms subst_tightRows
#print axioms subst_tightBlocks
#print axioms tight_at
#print axioms short_column
#print axioms shortDrop_of_rows

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
