import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussHit

/-! Every simultaneous hit yields a zero scalar phase for each dual
word, hence a positive lower bound in every retained channel. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborBox (packing residueBody silent)
open TerminalVacuumTorusCycles (trivialFrequencies)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem silent_sum (q b f v : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] trivialFrequencies q f v) :
    Γ ⊢[PRAAx] rem (combine q b f v) q ≐ zero := by
  unfold combine
  ipra_binduct_upto f
  · ipra_rw [sum_zero,rem_zero]
  · ipra_step [ih,hj] with [hq]
    ipra_rw [sum_succ',combine_at]
    have p := Common.pos_of_two_le hq
    have e := (h.allOpen.wk2.impE hj).eqTrans (rem_zero (Syn.shift q)).eqSymm
    refine (rem_add_congr p (ih.eqTrans (rem_zero _).eqSymm)
      (rem_mul_congr p (.eqRefl _) e)).eqTrans ?_
    ipra_rw [mul_zero,zero_add,rem_zero]

theorem simultaneous (B : Data) (b q y R w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (cut : Γ ⊢[PRAAx] le q (succ (inst1 B.K y)))
    (hit : Γ ⊢[PRAAx] inst1 B.E (atChannel b q y) ≐ one)
    (eq : Γ ⊢[PRAAx] ap2 (sumF (residueBody B.T B.V)) (inst1 B.F y)
      (packing (inst1 B.D y) R q w y) ≐ zero) :
    let x := atChannel b q y
    let u := reduce q (inst1 B.D y) R w
    Γ ⊢[PRAAx] le (inst2 (model B).Z.M u x+unitAt B q y) (inst2 (model B).Z.P u x+one) :=
  hit_lower B b q y R w hq cut hit (silent_sum _ _ _ _ hq (silent _ _ _ _ _ _ _ _ hq eq))

#print axioms simultaneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
