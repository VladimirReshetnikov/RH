import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSupportPoint

/-! At each used address, evaluate the trace functional on the
unit word. This reads the corresponding transposed coefficient
of the functional without any assumptions on its other entries. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem return_at (D : PTm 3) (E : PTm 2) (N s m z l i j : PTm n)
    (back : Γ ⊢[PRAAx] returnsEntries D E N s m z)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] returnsAt D E m z l i j := by
  ipra_specialize back at l as atL with [hl] using [returnsEntries,subst_returnsPlace]
  ipra_specialize atL at j as atJ with [hj] using [returnsPlace,subst_returnsColumn]
  ipra_elim atJ at i with [hi] using [returnsColumn,subst_returnsAt]

def testWord (D : PTm 3) (p m z t r c : PTm n) :=
  unitVector p m (inst3 D c r (pairT t z))

ipra_subst testWord

theorem test_pair (D : PTm 3) (E : PTm 2) (p N s m z a t r c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t s)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (back : Γ ⊢[PRAAx] returnsEntries D E N s m z)
    (low : Γ ⊢[PRAAx] lt (inst3 D c r (pairT t z)) m) :
    Γ ⊢[PRAAx] tracePair p N s a (layout D p N s (testWord D p m z t r c) z) ≐ cell p N a t r c := by
  have src := return_at _ _ _ _ _ _ _ _ _ back ht hc hr
  refine (at_one_point _ _ _ _ _ _ _ _ (cell p N a t r c) hp ht hr hc ?_).eqTrans
    (Euler.rem_small hp (Euler.rem_lt hp _))
  unfold onePoint placePoint rowPoint
  ipra_enter [hl,hi,hj] with [hp,hr,hc,back,low,src] using [subst_layout,subst_testWord,subst_cell,
    subst_returnsEntries,subst_returnsAt]
  have dst := return_at _ _ _ _ _ _ _ _ _ back hl hj hi
  have bit := address_unit _ _ _ _ _ _ _ _ _ _ _ _ hp hr hc hi hj src dst low
  refine (congrMul (.eqRefl _) ((layout_cell _ _ _ _ _ _ _ _ _ hp hl hj hi).eqTrans bit)).eqTrans ?_
  exact select_entry _ _ _ _ _ _ _ _ _ hr hc hi hj

#print axioms test_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
