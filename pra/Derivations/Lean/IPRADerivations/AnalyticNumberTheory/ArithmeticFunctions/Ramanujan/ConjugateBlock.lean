import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ConjugateLabel
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Conjugate halves of a sampled Ramanujan sum

Reversing the second block pairs each of its labels with the
corresponding label of the first block. The two sums therefore
differ after conjugation by at most q times the single sample error. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open Totient (phi)
open GRH.CharacterRootConjugateComplement (conjugateBudget)
open GRH.CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget)
open GRH.CharacterRootComplement (complementProductBudget)
open GRH.TerminalVacuumCyclotomicCompactTrace (compactBody compactTerm compact_at)
open GRH.TerminalVacuumRamanujanMobius (data subst_data)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalConjugationFiniteOperations (point_body_at point_sum)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_conjugateBudget {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (conjugateBudget : PTm n) = (conjugateBudget : PTm m) := by
  simp only [conjugateBudget,complementProductBudget,productBudget,PTm.subst_add,PTm.subst_mul,
    pw,subst_ap2,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero]

private theorem reversed_at (p k : PTm n) {P q i : PTm n}
    (size : Γ ⊢[PRAAx] phi P ≐ q+q) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] inst2 (reverseBody (offB compactBody)) i
      (GaussianRationalFiniteSumReversal.data q (pairT q (data p P k))) ≐
      compactTerm p P k (monus (phi P) (succ i)) := by
  have split : Γ ⊢[PRAAx] phi P ≐ (q + monus q (succ i)) + succ i := by
    ipra_lc natEq size + natEq (eq_add_of_le hi)
  have index := (congrMonus split (.eqRefl (succ i))).eqTrans (add_monus _ _)
  refine (reverse_body_at _ _ _ _).eqTrans ((inst2_offB_pair _ _ _ _).eqTrans ?_)
  exact (congrInst2 compactBody index.eqSymm (.eqRefl _)).eqTrans (compact_at p P k _)

/-- The second block tracks the conjugate of the first with an error uniform in k. -/
theorem conjugate_block (p k t : PTm n) {P q : PTm n} (hP : Γ ⊢[PRAAx] le two P)
    (size : Γ ⊢[PRAAx] phi P ≐ q+q) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (sum (offB compactBody) q (pairT q (data p P k)))
      (point (sum compactBody q (data p P k))) (q*conjugateBudget) (unit t) := by
  refine distance_congr (sum_reverse (offB compactBody) q (pairT q (data p P k)))
    (point_sum compactBody q (data p P k)).eqSymm (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist conjugateBudget (unit t) [hi] with [hP,size,hp] using
    [subst_conjugateBudget,subst_unit,subst_phasePrecisionFloor,phi,subst_ap2,two,subst_data,
     GaussianRationalFiniteSumReversal.subst_data,subst_pairT]
  ipra_scope i sh Δ
  rw [point_body_at]
  have left := reversed_at (sh p) (sh k) size hi
  have right := point_congr (compact_at (Γ := Δ) (sh p) (sh P) (sh k) i)
  have bound := conjugate_label (sh p) (sh k) (sh t) hP
    (lt_of_lt_of_le hi (le_of_eq_add size)) hp
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) bound

#print axioms subst_conjugateBudget
#print axioms conjugate_block

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
