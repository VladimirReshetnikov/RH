import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePairingAtlas

/-! A computed charge for the entire regular shell. The dual
cost is taken once on the small basis frame, and the other
term is the numerator at the zeroth transformed target. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr_parts subst_signed)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSeries.Family.Regular (Structure forms count subst_count)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborPartMatrix (table subst_table)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborSeries.Family.Regular (constant subst_constant)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianScalarDeterminant (scalarDet)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadMatrixTrace (same)
open SpreadNeighborGramFrame (frame subst_frame)
open SpreadNeighborMetricProgram (partners)
open SpreadNeighborSeries.Family.Regular (targets fits)
open GaussianPositiveRealArithmetic (numerator)
open SpreadNeighborGramPrice (cost paid)
open SpreadNeighborSquareShell (shell)
open SpreadNeighborShellProgram (Parameters parameters marks vectors)
open SpreadNeighborColumn (canonical)
open SpreadNeighborShellList (position)

def dual (A : Structure) (w : PTm 2) (H b f R z : PTm n) :=
  partners H b (matrixAt A w f z) f R

def charge (A : Structure) (w : PTm 2) (F P : PTm 1) (H b R z : PTm n) :=
  let f := inst1 F z
  let V := targetRows (targets P) (matrixProgram A w F) F
  cost (gram (dual A w H b f R z) b f) f + numerator (fstT (inst2 V zero z))

private theorem self (U b f : PTm n) :
    Γ ⊢[PRAAx] same (gram U b f) (gram U b f) f f := by
  ipra_enter [_hi,_hj] using [subst_gram,subst_cell]
  exact .eqRefl _

variable {F D P : PTm 1} {z H b C R : PTm n}

theorem room (e : Γ ⊢[PRAAx] inst1 D z ≐ initial F z) :
    Γ ⊢[PRAAx] le (initial F z) (inst1 D z) :=
  le_congr (.eqRefl _) e.eqSymm (le_refl _)

theorem funded (A : Structure) (w : PTm 2)
    (h : Γ ⊢[PRAAx] inst1 D z ≐ initial F z)
    (hf : Γ ⊢[PRAAx] le one (inst1 F z))
    (g : Γ ⊢[PRAAx] same (matrixAt A w (inst1 F z) z)
      (gram H b (inst1 F z)) (inst1 F z) (inst1 F z))
    (det : Γ ⊢[PRAAx] scalarDet (matrixAt A w (inst1 F z) z) (inst1 F z) ≐ signed R zero)
    (hr : Γ ⊢[PRAAx] le one R)
    (c : Γ ⊢[PRAAx] le (charge A w F P H b R z) C) :
    let f := inst1 F z
    let m := count f
    Γ ⊢[PRAAx] frame (positiveRow A w D F z) (Interleaved.columns H b f m)
      (Interleaved.columns (dual A w H b f R z) b f m) (b*m) (inst1 D z) C := by
  dsimp only
  ipra_rw [h] using [subst_frame]
  exact from_det A w (room h) hf g det hr (paid (self _ _ _) (le_trans (le_add_right _ _) c))

#print axioms funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
