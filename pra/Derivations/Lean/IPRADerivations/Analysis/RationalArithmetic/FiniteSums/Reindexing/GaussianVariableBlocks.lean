import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Foundations.VariableBlocks
import IPRADerivations.Core.InductTactics

/-! # Flattening Gaussian sums with variable block lengths

Block r starts after the sum of the preceding lengths. Splitting there
matches the next row exactly, including when its length is zero.
The lengths, row totals and individual entries may use different data. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianVariableBlocks

open_ipra

open LeanProofs.IPRA.Foundations.VariableBlocks (start subst_start)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalSyntheticDivision (qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (len f g : PTm 2) (K x y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ inst2 f (var 0) (Syn.shift y) ≐
    sum (offB g) (inst2 len (var 0) (Syn.shift x))
      (pairT (start len (var 0) (Syn.shift x)) (Syn.shift z)))

ipra_subst rows [Syn.subst_shift,Syn.shift_subst]

private theorem step (len f g : PTm 2) (r x y z : PTm n)
    (ih : Γ ⊢[PRAAx] sum f r y ≐ sum g (start len r x) z)
    (h : Γ ⊢[PRAAx] inst2 f r y ≐
      sum (offB g) (inst2 len r x) (pairT (start len r x) z)) :
    Γ ⊢[PRAAx] sum f (succ r) y ≐ sum g (start len (succ r) x) z := by
  have split := (sum_index_congr (Γ := Γ) g (sum_succ' len r x) (.eqRefl z)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split g (start len r x) (inst2 len r x) z)
  exact (GaussianRationalFiniteSum.sum_succ f r y).eqTrans ((qadd_congr ih h).eqTrans split.eqSymm)

theorem flatten (len f g : PTm 2) (K x y z : PTm n) (h : Γ ⊢[PRAAx] rows len f g K x y z) :
    Γ ⊢[PRAAx] sum f K y ≐ sum g (start len K x) z := by
  ipra_induct_upto K using [subst_sum,subst_start]
  · exact (GaussianRationalFiniteSum.sum_zero f y).eqTrans
      ((sum_index_congr g (sum_zero len x) (.eqRefl z)).eqTrans
        (GaussianRationalFiniteSum.sum_zero g z)).eqSymm
  · exact step len f g (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift z) Prf.hyp1 h.atBoundedStep

theorem flatten_closed (len f g : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (rows len f g (var 0) (var 1) (var 2) (var 3) ⟶
      sum f (var 0) (var 2) ≐ sum g (start len (var 0) (var 1)) (var 3)) :=
  closeUniv 4 (.impI (flatten len f g _ _ _ _ Prf.hyp0))

#print axioms flatten
#print axioms flatten_closed

end LeanProofs.IPRA.Analysis.GaussianVariableBlocks
