import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointTable
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTransportWitness

/-! # Isometric points selected by level indices

The point program pairs the selected row with its frame parameters.
Every index below the level count selects a retained row, so the frame
table supplies the local isometries of that point. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rep_row)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open RationalDoubleCoset
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointData (Y L mask : PTm 2) (N E C P U D b K x i : PTm n) :=
  pairT (levelRow Y L mask N E C P U D b K x i) (payload U (two*phi P) D x)

ipra_subst pointData [subst_pairT,subst_levelRow,subst_payload,phi]

def pointProgram (Y L mask : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 8 (var 1)))
    (pointData Y L mask (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 0) : PTm 10)

theorem point_program_at (Y L mask : PTm 2) (N E C P U D b K x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pointProgram Y L mask) i (levelArgs N E C P U D b K x) ≐
      pointData Y L mask N E C P U D b K x i := by
  refine (subst_pairVector_eq (k := 8)
    (pointData Y L mask (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 0)) i ![N,E,C,P,U,D,b,K,x]).eqTrans ?_
  rw [subst_pointData]
  exact .eqRefl _

theorem level_row (Y L mask : PTm 2) (N E C P U D b K x r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (levelCount Y L mask N E C P U D b K x)) :
    let i := levelRow Y L mask N E C P U D b K x r
    Γ ⊢[PRAAx] lt i N ⋏ neg (inst2 mask i (classArgs E C P U D x) ≐ zero) ⋏
      levelIndex Y L mask N E C P U D b K x i ≐ r :=
  rep_row mask (levelKey Y L mask) N (classArgs E C P U D x) (keyData N E C P U D b K x) r hr

theorem level_point {Y L mask : PTm 2} {N E a C P U D R b K x r : PTm n}
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hr : Γ ⊢[PRAAx] lt r (levelCount Y L mask N E C P U D b K x)) :
    Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C (two*phi P)) U (two*phi P) D
      (inst2 (pointProgram Y L mask) r (levelArgs N E C P U D b K x)) := by
  ipra_rw [point_program_at Y L mask N E C P U D b K x r]
    using [subst_isometricPoint,subst_basisTraceGram,subst_inst2,subst_levelArgs,phi]
  have row := level_row Y L mask N E C P U D b K x r hr
  exact frame_point (frame_table_at t row.andE₁ row.andE₂.andE₁)

ipra_subst frameTable [onRows,subst_inst2,subst_classArgs,subst_classFrame,phi]

theorem level_points {Y L mask : PTm 2} {N E a C P U D R x : PTm n} (b K : PTm n)
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x) :
    Γ ⊢[PRAAx] pointList L (pointProgram Y L mask) (levelCount Y L mask N E C P U D b K x)
      E a C U (two*phi P) D (levelArgs N E C P U D b K x) := by
  unfold pointList
  ipra_enter [hr] with [t] using [subst_frameTable,subst_levelCount,subst_levelArgs,phi]
  exact level_point t hr

#print axioms subst_frameTable
#print axioms level_points
#print axioms subst_pointData
#print axioms point_program_at
#print axioms level_row
#print axioms level_point

end LeanProofs.IPRA.Analysis.CyclotomicFrame
