import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityReindex

/-! Fold the four direction arrays back into the literal skew sum of samples and obtain the two parity sums. -/

set_option autoImplicit false
set_option maxHeartbeats 146000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTotal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd)
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual)
open GaussianRationalFubini (rowFirst rowBody rowSumBody row_entry row_sum_at)
open GaussianRationalSyntheticDivision (qadd_congr)
open TerminalVacuumJacobiSigmaParityProgram (Op parameters subst_parameters plane plane_at)
open TerminalVacuumJacobiSigmaParityCut (skew)
open TerminalVacuumJacobiSigmaParityRadius (width subst_width)
open TerminalVacuumJacobiSigmaParityReindex (fourSum four_congr centered transformed matrices)
local notation "AB" => GaussianRationalFiniteSum.addBody
local notation "pack" => TerminalVacuumJacobiSigmaParityCut.args
local notation "inner" => TerminalVacuumJacobiSigmaParityCut.innerBody
local notation "outer" => TerminalVacuumJacobiSigmaParityCut.outerBody

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directions (f : Bool → Bool → PTm 2) :=
  AB (AB (f false false) (f false true)) (AB (f true false) (f true true))

theorem entry (f : Bool → Bool → PTm 2) (i x : PTm n) :
    inst2 (directions f) i x = fourSum (fun l w => inst2 (f l w) i x) := by
  simp only [directions,fourSum,GaussianRationalFiniteSum.inst2_addBody]

theorem total (f : Bool → Bool → PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] sum (directions f) M x ≐ fourSum (fun l w => sum (f l w) M x) :=
  (GaussianRationalFiniteSum.sum_add _ _ _ _).eqTrans (qadd_congr
    (GaussianRationalFiniteSum.sum_add _ _ _ _) (GaussianRationalFiniteSum.sum_add _ _ _ _))

def rows (l w : Bool) := rowBody (plane (.sample l w))
def totals (l w : Bool) := rowSumBody (plane (.sample l w))

private theorem cell (p q N c e L H i j : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] inst2 (directions rows) j (pairT i (parameters p q N c e L H a b r s)) ≐
      inst2 inner j (pairT i (pack p q N c e L a b r s)) := by
  rw [entry]
  refine Prf.eqTrans ?_ (TerminalVacuumJacobiSigmaParityCut.inner_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  let f := fun l w => TerminalVacuumJacobiSigmaParityBoundary.clippedCell l w p q N c e L i j a b r s
  refine TerminalVacuumJacobiSigmaParityReindex.four_congr (fun l w => inst2 (rows l w) j (pairT i (parameters p q N c e L H a b r s))) f ?_
  intro l w
  exact (row_entry _ _ _ _).eqTrans (plane_at (.sample l w) p q N c e L H i j a b r s)

private theorem line (p q N c e L H i : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] inst2 (directions totals) i (pairT H (parameters p q N c e L H a b r s)) ≐
      inst2 outer i (pairT H (pack p q N c e L a b r s)) := by
  rw [entry]
  let x := parameters p q N c e L H a b r s
  have f := TerminalVacuumJacobiSigmaParityReindex.four_congr (Γ := Γ)
    (fun l w => inst2 (totals l w) i (pairT H x))
    (fun l w => sum (rows l w) H (pairT i x))
    (fun l w => row_sum_at (plane (.sample l w)) i H x)
  refine f.eqTrans ((total rows H (pairT i x)).eqSymm.eqTrans
    (Prf.eqTrans ?_ (TerminalVacuumJacobiSigmaParityCut.outer_at _ _ _).eqSymm))
  unfold x
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hj] using [subst_parameters,TerminalVacuumJacobiSigmaParityCut.subst_args]
  exact cell _ _ _ _ _ _ _ _ _ _ _ _ _

theorem combine (p q N c e L H : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] centered H (parameters p q N c e L H a b r s) ≐ skew p q N c e L H a b r s := by
  refine (total totals H (pairT H (parameters p q N c e L H a b r s))).eqSymm.eqTrans ?_
  unfold skew
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hi] using [subst_parameters,TerminalVacuumJacobiSigmaParityCut.subst_args]
  exact line _ _ _ _ _ _ _ _ _ _ _ _

theorem reindex (p q N c e L H : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (fit : Γ ⊢[PRAAx] le (width N L b s) H) :
    Γ ⊢[PRAAx] skew p q N c e L H a b r s ≐ transformed L (parameters p q N c e L H a b r s) :=
  (combine _ _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (matrices _ _ _ _ _ _ _ _ _ _ _ hN hH fit)

#print axioms entry
#print axioms total
#print axioms combine
#print axioms reindex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTotal
