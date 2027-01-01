import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrim
import IPRADerivations.Core.PredecessorBounds

/-! # Branching after removing leading rows

Trimming a common number of rows preserves branching until the smaller
dimension runs out. Trimming one further row gives a branch back to
the preceding diagram when the original columns have a spare row. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingExtension (fits)
open TerminalFillingProductAction (height subst_height dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D C d j p k : PTm n}

def dimensionsAtLeast (D d p : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  le (Syn.shift p) (dimension (entry (Syn.shift D) (var 0))))

def spareRow (D d : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  lt (height (entry (Syn.shift D) (var 0))) (dimension (entry (Syn.shift D) (var 0))))

ipra_subst dimensionsAtLeast [subst_dimension,subst_entry]
ipra_subst spareRow [subst_height,subst_dimension,subst_entry]

theorem dimensionsAtLeast_at (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d p) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] le p (dimension (entry D k)) := by
  ipra_elim cap at k with [hk] using [dimensionsAtLeast,subst_dimension,subst_entry]

theorem dimensions_mono (hj : Γ ⊢[PRAAx] le j p) (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d p) :
    Γ ⊢[PRAAx] dimensionsAtLeast D d j := by
  unfold dimensionsAtLeast
  ipra_enter [hk] with [hj,cap] using [subst_dimensionsAtLeast,subst_dimension,subst_entry]
  exact le_trans hj (dimensionsAtLeast_at cap hk)

theorem spareRow_at (slack : Γ ⊢[PRAAx] spareRow D d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] lt (height (entry D k)) (dimension (entry D k)) := by
  ipra_elim slack at k with [hk] using [spareRow,subst_height,subst_dimension,subst_entry]

theorem spare_fits (slack : Γ ⊢[PRAAx] spareRow D d) : Γ ⊢[PRAAx] fits D d := by
  unfold fits
  ipra_enter [hk] with [slack] using [subst_spareRow,subst_height,subst_dimension,subst_entry]
  exact le_of_lt (spareRow_at slack hk)

theorem trim_branches (j : PTm n) (b : Γ ⊢[PRAAx] branches D C d)
    (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d j) :
    Γ ⊢[PRAAx] branches (trim D d j) (trim C d j) d := by
  unfold branches branchColumn
  ipra_enter [hk] with [b,cap] using [subst_branches,subst_dimensionsAtLeast,subst_trim,
    subst_entry,subst_height,subst_dimension]
  ipra_scope k sh Δ shifting [D,C,j]
  have lo := trim_height D' j' hk
  have hi := trim_height C' j' hk
  have col := branch_at b hk
  refine .andI (le_congr lo.eqSymm hi.eqSymm (trim_mono _ col.andE₁)) (.andI
    (le_congr hi.eqSymm (congrSucc lo.eqSymm) (Order.monus_le_of_le_add ?_))
    (lt_congr (trim_dimension D' j' hk).eqSymm (trim_dimension C' j' hk).eqSymm ?_))
  · exact le_trans col.andE₂.andE₁ (le_congr (.eqRefl _) (add_succ _ _).eqSymm
      (Order.succ_le_succ (Common.le_add_monus _ _)))
  exact le_congr (Common.monus_succ_of_le (dimensionsAtLeast_at cap hk)) (.eqRefl _)
    (trim_mono j' col.andE₂.andE₂)

theorem trim_room (j : PTm n) (r : Γ ⊢[PRAAx] room D C d)
    (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d j) :
    Γ ⊢[PRAAx] room (trim D d j) (trim C d j) d := by
  dsimp only [room]
  ipra_enter [hk] with [r,cap] using [subst_room,subst_dimensionsAtLeast,subst_trim,
    subst_entry,subst_height,subst_dimension]
  ipra_scope k sh Δ shifting [D,C,j]
  have col := room_at r hk
  have x := trim_dimension D' j' hk
  refine .andI ?_ (le_congr (trim_height C' j' hk).eqSymm x.eqSymm (trim_mono _ col.andE₂))
  exact ipra_chain [trim_dimension C' j' hk,congrMonus col.andE₁ (.eqRefl j'),
    Common.monus_succ_of_le (dimensionsAtLeast_at cap hk),← congrSucc x]

theorem trim_step (hj : Γ ⊢[PRAAx] lt j p) (cap : Γ ⊢[PRAAx] dimensionsAtLeast D d p)
    (slack : Γ ⊢[PRAAx] spareRow D d) :
    let A := trim D d (succ j)
    let B := trim D d j
    Γ ⊢[PRAAx] branches A B d ⋏ room A B d := by
  dsimp only
  have next := dimensions_mono hj cap
  refine .andI ?_ ?_
  · unfold branches branchColumn
    ipra_enter [hk] with [next] using [subst_dimensionsAtLeast,subst_trim,subst_entry,subst_height,subst_dimension]
    ipra_scope k sh Δ shifting [D,j]
    have lo := (trim_height D' (succ j') hk).eqTrans (monus_succ _ _)
    have hi := trim_height D' j' hk
    refine .andI (le_congr lo.eqSymm hi.eqSymm (Common.predecessor_le _)) (.andI
      (le_congr hi.eqSymm (congrSucc lo.eqSymm) (Common.le_succ_pred _)) ?_)
    refine le_congr (.eqRefl _) (Prf.eqSymm ?_) (le_refl _)
    exact ipra_chain [trim_dimension D' j' hk,Common.monus_succ_of_lt (dimensionsAtLeast_at next hk),
      ← congrSucc (trim_dimension D' (succ j') hk)]
  · dsimp only [room]
    ipra_enter [hk] with [next,slack] using [subst_dimensionsAtLeast,subst_spareRow,subst_trim,
      subst_entry,subst_height,subst_dimension]
    ipra_scope k sh Δ shifting [D,j]
    have x := trim_dimension D' (succ j') hk
    refine .andI ?_ (le_congr ((succ_monus_succ _ _).eqTrans (trim_height D' j' hk).eqSymm)
      x.eqSymm (trim_mono (succ j') (spareRow_at slack hk)))
    exact ipra_chain [trim_dimension D' j' hk,Common.monus_succ_of_lt (dimensionsAtLeast_at next hk),
      ← congrSucc x]

#print axioms subst_dimensionsAtLeast
#print axioms subst_spareRow
#print axioms dimensionsAtLeast_at
#print axioms dimensions_mono
#print axioms spareRow_at
#print axioms spare_fits
#print axioms trim_branches
#print axioms trim_room
#print axioms trim_step

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
