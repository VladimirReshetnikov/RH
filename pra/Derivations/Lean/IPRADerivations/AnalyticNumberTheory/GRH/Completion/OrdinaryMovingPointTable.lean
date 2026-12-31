import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPaddedTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingShortFrame

/-! # A frame table for a finite family of ordinary points

The resulting table has the energy parameter required in the ordinary
point quotient. Its point decoder and mask agree with the original
ones on every row below N. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (classArgs familyMask family_mask family_table frameTable)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open RationalDoubleCoset (familyArgs familyCutoff family_point isometricRows paddedRows
  payload point shortRows)
open TerminalLiftKernel.Program (traceEnergy)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L V mask : PTm 2} {U z N i : PTm n}

def movingArgs (d X U z : PTm n) :=
  let A := atLevel d X
  familyArgs A.E A.C U (two*fullCount (num 18480) X) A.scale z

def movingCutoff (L V : PTm 2) (N d X U z : PTm n) :=
  let A := atLevel d X
  familyCutoff L V N A.E A.C U (two*fullCount (num 18480) X) A.scale z

theorem moving_mask (mask : PTm 2) (d X U D z i : PTm n) :
    let A := atLevel d X
    let P := conductor (num 18480) X
    Γ ⊢[PRAAx] inst2 (familyMask mask) i (classArgs A.E A.C P U D (movingArgs d X U z)) ≐
      inst2 mask i z :=
  family_mask mask (atLevel d X).E (atLevel d X).C (conductor (num 18480) X) U D (atLevel d X).scale z i

theorem moving_point_at (L V : PTm 2) (p d X U z : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    let h := two*fullCount (num 18480) X
    let D := movingCutoff L V N d X U z
    Γ ⊢[PRAAx] point (paddedRows L V) p D (U*h) (pairT i (payload U h D (movingArgs d X U z))) ≐
      point L p (fstT (inst2 V i z)) (U*h) (sndT (inst2 V i z)) :=
  family_point L V p (atLevel d X).E (atLevel d X).C U
    (two*fullCount (num 18480) X) (atLevel d X).scale z hi

theorem moving_table (d X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (hu : Γ ⊢[PRAAx] le one U)
    (valid : Γ ⊢[PRAAx] isometricRows L V mask N (atLevel d X).E (atLevel d X).a (atLevel d X).C
      U (two*fullCount (num 18480) X) z) :
    let A := atLevel d X
    let P := conductor (num 18480) X
    let D := movingCutoff L V N d X U z
    Γ ⊢[PRAAx] frameTable (shortRows L V) (paddedRows L V) (familyMask mask)
      N A.E A.a A.C P U D (U*traceEnergy P d U) (movingArgs d X U z) := by
  have size := scale_bounds d X res
  have dual := moving_dual_frame d X res
  exact family_table (conductor (num 18480) X) hu size.andE₁ size.andE₂
    (trace_basis_at_level d X res) dual.andE₁ dual.andE₂ valid

#print axioms moving_mask
#print axioms moving_point_at
#print axioms moving_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
