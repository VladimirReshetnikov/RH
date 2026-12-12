import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanModeProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Store the finite Ramanujan projector as a square matrix in the
original residue and frequency addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanModeMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (row row_entry rowFirst row_sum_at)
open GaussianRationalMetric (distanceBounded)
open QSumTactics (qsum_distance_bounded)
open TerminalVacuumRamanujanModeProduct (original modeled subst_original subst_modeled term_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P A i : PTm n) := pairT (pairT p P) (pairT A i)

def cell (model : Bool) (p P A i j k : PTm n) :=
  if model then modeled p P A i j k else original p P A i j k

def matrix (model : Bool) : PTm 3 :=
  let left := fstT (var 2)
  let right := sndT (var 2)
  cell model (fstT left) (sndT left) (fstT right) (sndT right) (var 0) (var 1)

def pairBudget : PTm n := cyclicProductBudget+cyclicProductBudget

ipra_subst data

private theorem subst_cell {m : ℕ} (σ : Fin n → PTm m) (model : Bool) (p P A i j k : PTm n) :
    Syn.subst σ (cell model p P A i j k) =
      cell model (Syn.subst σ p) (Syn.subst σ P) (Syn.subst σ A) (Syn.subst σ i) (Syn.subst σ j) (Syn.subst σ k) := by
  cases model <;> simp [cell,subst_original,subst_modeled]

theorem subst_pairBudget {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (pairBudget : PTm n) = (pairBudget : PTm m) := by
  simp only [pairBudget,cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
    CharacterRootPhaseCutoffs.productBudget,two,one,pw,subst_ap2,PTm.subst_mul,PTm.subst_add,
    PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

theorem matrix_at (model : Bool) (p P A i j k : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix model) j k (data p P A i) ≐ cell model p P A i j k := by
  simp only [matrix,inst3,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  unfold data
  have head := fst_pair (Γ := Γ) (pairT p P) (pairT A i)
  have tail := snd_pair (Γ := Γ) (pairT p P) (pairT A i)
  ipra_congr (cell model (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [head.fstE,head.sndE,tail.fstE,tail.sndE,.eqRefl j,.eqRefl k] using [subst_cell]

private theorem row_distance (p P A i j t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hj : Γ ⊢[PRAAx] lt j P) (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (row (matrix false) j P (data p P A i))
      (row (matrix true) j P (data p P A i)) (P*pairBudget) (unit t) := by
  apply qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive t)
  ipra_enter [hk] with [hP,hj,late] using [subst_data,subst_phasePrecisionFloor,subst_unit,subst_pairBudget,one]
  ipra_scope k sh Δ
  let y := data (sh p) (sh P) (sh A) (sh i)
  have l := (row_entry (Γ := Δ) (matrix false) (sh j) k y).eqTrans
    (matrix_at false (sh p) (sh P) (sh A) (sh i) (sh j) k)
  have r := (row_entry (Γ := Δ) (matrix true) (sh j) k y).eqTrans
    (matrix_at true (sh p) (sh P) (sh A) (sh i) (sh j) k)
  simpa only [k,y,pairBudget,sh,Syn.shift,GaussianRationalFubini.row_body_at,subst_pairBudget] using
    distance_congr l.eqSymm r.eqSymm (.eqRefl _) (.eqRefl _)
      (term_distance (sh p) (sh P) (sh A) (sh i) (sh j) k (sh t) hP (le_of_lt hj) (le_of_lt hk) late)

theorem total_distance (p P A i t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (rowFirst (matrix false) P P (data p P A i))
      (rowFirst (matrix true) P P (data p P A i)) (P*(P*pairBudget)) (unit t) := by
  apply qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive t)
  ipra_enter [hj] with [hP,late] using [subst_data,subst_phasePrecisionFloor,subst_unit,subst_pairBudget,one]
  ipra_scope j sh Δ
  let y := data (sh p) (sh P) (sh A) (sh i)
  simpa only [j,y,sh,Syn.shift,GaussianRationalFubini.row_sum_body_at,subst_pairBudget] using
    distance_congr (row_sum_at (matrix false) j (sh P) y).eqSymm
      (row_sum_at (matrix true) j (sh P) y).eqSymm (.eqRefl _) (.eqRefl _)
      (row_distance (sh p) (sh P) (sh A) (sh i) j (sh t) hP hj late)

#print axioms matrix_at
#print axioms total_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanModeMatrix
