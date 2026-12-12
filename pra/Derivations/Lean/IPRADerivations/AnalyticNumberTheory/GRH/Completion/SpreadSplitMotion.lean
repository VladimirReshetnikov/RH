import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSweep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitTally

/-! Restrict the translation law to the two linear forms actually
tested by the program. A single direction of disagreement gives
all columns of the needed zero sum. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (rowBody)
open GaussianRationalHorner (qzero)
open SpreadClassMass (unitPhase subst_unitPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearAt (A L X P : PTm 2) (p N s z d g k i j : PTm n) :=
  let i' := inst2 P i (pairT j (pairT k z))
  lhs L p z d i' ≐ rem (lhs L p z d i + lhs L p z d k * j) p ⋏
    rhs A X p N s z d g i' ≐ rem (rhs A X p N s z d g i + rhs A X p N s z d g k * j) p

def along (A L X P : PTm 2) (p N s z d g k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift p) ⟶
    linearAt A L X P (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift z)
      (Syn.shift d) (Syn.shift g) (Syn.shift k) (Syn.shift i) (var 0))

def direction (A L X P Q : PTm 2) (p N s V z d g k : PTm n) :=
  motions P Q V p (pairT k z) ⋏ Fm.all (lt (var 0) (Syn.shift V) ⟶
    along A L X P (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift z)
      (Syn.shift d) (Syn.shift g) (Syn.shift k) (var 0))

ipra_subst linearAt [rem,subst_ap2]
ipra_subst along [Syn.subst_shift,Syn.shift_subst]
ipra_subst direction [Syn.subst_shift,Syn.shift_subst]

theorem line_at_shift (A L X P : PTm 2) (p N s z d g k i : PTm n)
    (h : Γ ⊢[PRAAx] along A L X P p N s z d g k i) :
    Γ ⊢[PRAAx] affineLine (rowBody (grid A L X)) P p i (pairT k z) (pairT d (pairT g (data p N s z)))
      (lhs L p z d i) (rhs A X p N s z d g i) (lhs L p z d k) (rhs A X p N s z d g k) := by
  unfold affineLine
  ipra_enter [hj] using [subst_lhs,subst_rhs,subst_data]
  have e := h.allOpen.wk.impE hj
  ipra_pair_simp using [subst_inst3,subst_unitPhase]
  ipra_rw [e.andE₁.eqSymm,e.andE₂.eqSymm] using [subst_unitPhase,subst_lhs,subst_rhs,subst_inst3]
  exact grid_at A L X _ _ _ _ _ _ _

theorem direction_zero (A L X P Q : PTm 2) (p N s V z d g k : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (ne : Γ ⊢[PRAAx] neg (lhs L p z d k ≐ rhs A X p N s z d g k))
    (h : Γ ⊢[PRAAx] direction A L X P Q p N s V z d g k) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row (grid A L X) d V (pairT g (data p N s z)) ≐ qzero := by
  refine orbit_zero _ P Q V p (pairT k z) _ (le_trans Common.one_le_two f.andE₁) h.andE₁ ?_
  ipra_enter [hi] with [f,ne] using [subst_field,neg,subst_lhs,subst_rhs,subst_data]
  have r := line_at_shift A L X P _ _ _ _ _ _ _ _ (h.andE₂.allOpen.wk.impE hi)
  exact sweep _ _ _ _ _ _ _ _ _ _ f.andE₂.andE₂ (Euler.rem_lt f.andE₁ _) (pair_lt _ _ _ _ _ f.andE₁) ne r

#print axioms line_at_shift
#print axioms direction_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
