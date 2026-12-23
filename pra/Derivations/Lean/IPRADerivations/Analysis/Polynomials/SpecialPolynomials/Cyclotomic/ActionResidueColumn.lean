import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicResidueProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ActionOrbit
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReductionIntegral

/-! # Residue programs for a cyclotomic multiplication matrix

Column j is a sum of the reduced powers starting at j, with coefficients
in descending order. The bound on the degree ensures that all of the
requested powers already occur in the reduction table. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow)
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot)
open GaussianResidueDot
open SpreadNeighborIntegralResidue (subst_holds)
open SpreadNeighborTraceReduction (reduction subst_reduction matrix_integer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D G j : PTm n}

def orbitResidue : PTm 2 :=
  let u := sndT (var 1)
  let x := sndT u
  let D := sndT x
  inst2 matrixResidueColumn (var 0) (pairT (fstT x) (pairT (reduction D)
    (fstT u + slot (phi D) (fstT (var 1)))))

def actionResidue : PTm 2 :=
  let t := sndT (var 1)
  let x := fstT t
  inst2 (columnSum orbitResidue rowResidue) (var 0)
    (pairT (phi (sndT x)) (pairT (pairT (fstT (var 1)) x) (pairT (fstT x) (sndT t))))

theorem orbit_residue_at (q D i j b : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitResidue i (pairT b (pairT j (pairT q D))) ≐
      inst2 matrixResidueColumn i (pairT q (pairT (reduction D) (j + slot (phi D) b))) := by
  unfold orbitResidue
  generalize matrixResidueColumn = f
  ipra_eval! [subst_inst2,subst_pairT,subst_reduction,subst_slot,phi]

theorem action_residue_at (q D G i j : PTm n) :
    Γ ⊢[PRAAx] inst2 actionResidue i (pairT j (pairT (pairT q D) G)) ≐
      inst2 (columnSum orbitResidue rowResidue) i
        (pairT (phi D) (pairT (pairT j (pairT q D)) (pairT q G))) := by
  unfold actionResidue
  generalize columnSum orbitResidue rowResidue = f
  ipra_eval! [subst_inst2,subst_pairT,phi]

theorem reads_action_column (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] le (phi D + phi D) D)
    (hG : Γ ⊢[PRAAx] integerRows G (phi D) zero) (hj : Γ ⊢[PRAAx] lt j (phi D)) :
    Γ ⊢[PRAAx] readsColumn actionResidue q (phi D) (action (cyclotomicRow D) G (phi D)) j
      (pairT j (pairT (pairT q D) G)) := by
  unfold readsColumn
  ipra_enter [hi] with [hq,hD,bound,hG,hj] using
    [subst_integerRows,subst_action,subst_cyclotomicRow,subst_pairT,phi]
  ipra_rw [action_residue_at,action_dot _ _ _ _ _ hi hj] using [subst_holds]
  refine holds_column_sum orbitResidue rowResidue _ _ _ _ _ _ _ _ _ hq ?_ ?_
  · ipra_enter [hb] with [hD,bound,hi,hj] using
      [subst_pairT,subst_actionOrbit,subst_cyclotomicRow,subst_slot,phi]
    ipra_rw [orbit_residue_at,action_orbit_at _ _ _ _ bound hi hj hb] using [subst_holds]
    exact holds_matrix_residue_column _ _ _ _ (matrix_integer hD hi (action_orbit_lt _ _ _ bound hj hb))
  · ipra_enter [hb] with [hG] using [subst_actionWeights,subst_integerRows,subst_pairT,phi]
    exact weight_holds _ _ _ _ hG hb

#print axioms orbit_residue_at
#print axioms action_residue_at
#print axioms reads_action_column

end LeanProofs.IPRA.Analysis.RationalMonicAction
