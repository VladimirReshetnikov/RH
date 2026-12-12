import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLiftDiagrams

/-! Count the later column heights strictly above a given row by
subtracting two finite counts of multiples of the original rank step. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchDiagramHeights

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (count_multiples_succ mulBody)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit)
open TerminalGainArchLiftDiagrams (size initialColumns laterColumns)
open TerminalGainArchRowReserve (finalRank)
open LeanProofs.IPRA.SumTactics (sum_split_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Number of positive multiples of `s` strictly above `l` and at most `j·s`,
with `l ≤ j·s`. The zero multiple contributes equally to both prefixes. -/
def above (l j s : PTm n) := ap2 (sumF (offB mulBody))
  (monus (succ (j*s)) (succ l)) (pairT (succ l) s)

theorem count (l j s : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hl : Γ ⊢[PRAAx] le l (j*s)) :
    Γ ⊢[PRAAx] above l j s ≐ monus j (quo l s) := by
  let c := quo l s
  let A := above l j s
  have pos := Common.pos_of_one_le hs
  have split := sum_split_of_le mulBody (x := s)
    (le_congr (succ_eq_add_one l).eqSymm (succ_eq_add_one (j*s)).eqSymm (add_le_add_right one hl))
  have exactTop := Division.quo_eq_mul pos (mul_comm j s)
  have top : Γ ⊢[PRAAx] ap2 (sumF mulBody) (succ (j*s)) s ≐ succ j :=
    (count_multiples_succ pos).eqTrans (congrSucc exactTop)
  have low : Γ ⊢[PRAAx] ap2 (sumF mulBody) (succ l) s ≐ succ c := count_multiples_succ pos
  have sum : Γ ⊢[PRAAx] succ j ≐ succ c+A := top.eqSymm.eqTrans (split.eqTrans (congrAdd low (.eqRefl A)))
  have total : Γ ⊢[PRAAx] j ≐ c+A := succ_inj (sum.eqTrans (succ_add c A))
  have left : Γ ⊢[PRAAx] monus j c ≐ monus (A+c) (zero+c) :=
    congrMonus (total.eqTrans (add_comm c A)) (zero_add c).eqSymm
  exact (left.eqTrans ((monus_add_add A zero c).eqTrans (monus_zero A))).eqSymm

/-- At rows of the original lift, the tall-height contribution agrees with
the independently computed column count on the corresponding interval. -/
theorem exact_row (k r a w j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (finalRank k j r)) :
    let s := num 5*r+one
    Γ ⊢[PRAAx] size k r a w j i ≐
      eqb i zero*a+ltBit i k*initialColumns k r w+above (monus i k) j s*laterColumns r := by
  intro s
  have hs : Γ ⊢[PRAAx] le one s := le_add_left _ _
  have bound : Γ ⊢[PRAAx] le (monus i k) (j*s) := Order.monus_le_of_le_add (le_of_lt hi)
  exact congrAdd (.eqRefl _) (congrMul (count (monus i k) j s hs bound).eqSymm (.eqRefl _))

#print axioms exact_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchDiagramHeights
