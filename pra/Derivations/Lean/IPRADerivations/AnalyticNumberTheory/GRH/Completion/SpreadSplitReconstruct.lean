import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitProbePair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitReturnAddress

/-! Reconstruct an annihilating tuple from its own entries. At
a used digit the reverse address supplies the original entry.
At an omitted coordinate the unit probe forces it to be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadKrylov (below)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reconstruct (D : PTm 3) (E : PTm 2) (p N s m a z : PTm n) :=
  layout D p N s (unpack E p N m z a) z

ipra_subst reconstruct

theorem restore_cell (D : PTm 3) (E : PTm 2) (p N s m u a l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let z := shapeData N s m u
    (Γ ⊢[PRAAx] returnsAt D E m z l i j) →
    (Γ ⊢[PRAAx] annihilates (complement D) p N s (capacity N s) a z) →
    (Γ ⊢[PRAAx] cell p N (reconstruct D E p N s m a z) l i j ≐ cell p N a l i j) := by
  intro z back h
  refine (layout_cell _ _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ?_
  ipra_cases (lt_or_le (inst3 D i j (pairT l z)) m) as [low,high] with [hp,hl,hi,hj,back,h]
  · exact return_cell D E p N m z a l i j hp back low
  · have hw : _ ⊢[PRAAx] lt (unpack E p N m z a) (pw p m) := below _ _ _ _ hp
    exact (coef_high_zero (le_trans Common.one_le_two hp) hw high).eqTrans
      (omitted_zero D p N s m u a l i j hp hl hi hj h high).eqSymm

theorem restore_column (D : PTm 3) (E : PTm 2) (p N s m u a l j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j N) :
    let z := shapeData N s m u
    (Γ ⊢[PRAAx] returnsColumn D E N m z l j) →
    (Γ ⊢[PRAAx] annihilates (complement D) p N s (capacity N s) a z) →
    (Γ ⊢[PRAAx] column p N (reconstruct D E p N s m a z) l j ≐ column p N a l j) := by
  intro z back h
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (column p N (reconstruct D E p N s m a z) l j)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (column p N a l j)) (var 0)) := by
    unfold z at h back ⊢
    ipra_enter [hi] with [hp,hl,hj,h,back] using [subst_column,subst_reconstruct,subst_shapeData,
      subst_annihilates,subst_capacity,subst_digit,subst_returnsColumn]
    refine (column_digit _ _ _ _ _ _ hp hi).eqTrans (Prf.eqTrans ?_ (column_digit _ _ _ _ _ _ hp hi).eqSymm)
    ipra_specialize back at (var 0) as addr with [hi] using [returnsColumn,subst_returnsAt]
    exact restore_cell D E _ _ _ _ _ _ _ _ _ hp hl hi hj addr h
  exact word_ext (le_trans Common.one_le_two hp) (column_lt _ _ _ _ _ hp)
    (column_lt _ _ _ _ _ hp) (e.allOpen.wk.impE .hyp0)

#print axioms restore_cell
#print axioms restore_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
