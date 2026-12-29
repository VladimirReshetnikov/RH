import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnOrbitTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotCoverage

/-! # Intertwining by the orbit matrix

Every regular column belongs to some copy, with unique marked
and complementary coordinates. The orbit calculation therefore
gives the matrix identity simultaneously for every slot value. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth subst_signatureDepth multiplicativeAction
  subst_multiplicativeAction commutingTest subst_commutingTest)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (subst_transpose)
open RationalArgmin (subst_rationalEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {q p d f j i a h U m y : PTm n}

theorem orbitMatrix.intertwines (c l Z : PTm n) (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    let H := orbitMatrix A q p d f j a h c U m y l Z
    Γ ⊢[PRAAx] slotDualRow A q p d f j zero zero a h m y l H H i := by
  dsimp only [slotDualRow,matEq,matEqRow]
  ipra_enter [hx,hk] with [hf,hp,hj,act,comm,hi] using [subst_field,subst_multiplicativeAction,
    subst_commutingTest,subst_signatureDepth,subst_ap2,Tuple.subst_total,Simultaneous.subst_total,
    subst_cell,subst_rationalEq,subst_matMul,subst_transpose,subst_fixedAction,subst_inst2,
    subst_slotLift,subst_orbitMatrix]
  ipra_scope [x,k] _ _ shifting [c,Z]
  refine slotColumn.cells hf.andE₁ hp hj hk ?_
  intro b r t w hb hr ht hw
  exact orbitMatrix.agree c' Z' hf hp hj act comm hr ht hi hw hb hx

theorem orbitMatrix.links (c l Z : PTm n) (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U) :
    let H := orbitMatrix A q p d f j a h c U m y l Z
    Γ ⊢[PRAAx] slotLinks A q p d f j zero zero a h m y l H H := by
  dsimp only [slotLinks]
  ipra_enter [hi] with [hf,hp,hj,act,comm] using [subst_field,subst_multiplicativeAction,
    subst_commutingTest,subst_signatureDepth,subst_ap2,subst_slotDualRow,subst_orbitMatrix]
  exact orbitMatrix.intertwines _ _ _ hf hp hj act comm hi

#print axioms orbitMatrix.intertwines
#print axioms orbitMatrix.links

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
