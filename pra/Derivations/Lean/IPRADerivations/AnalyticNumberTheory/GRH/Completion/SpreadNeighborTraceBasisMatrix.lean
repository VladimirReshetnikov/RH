import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisProduct

/-! Compute the trace pairing matrix from multiplication
and a linear functional. Its entry at a,b is the sum of
the coefficients of eₐeᵦ times the chosen trace weights. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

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

def pairingBody (A : Structure) (w : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let z := sndT (var 1)
  qmul (inst2 w (var 0) z) (coefficient A (var 0) (fstT u) (sndT u) z)

def pairing (A : Structure) (w : PTm 2) (f i j z : PTm n) := sum (pairingBody A w) f (pos i j z)

def cellBody (A : Structure) (w : PTm 2) : PTm 2 :=
  let u := sndT (var 1)
  pairing A w (fstT u) (fstT (var 1)) (var 0) (sndT u)

def matrixAt (A : Structure) (w : PTm 2) (f z : PTm n) :=
  table (cellBody A w) f (pairT f z)

def matrixProgram (A : Structure) (w : PTm 2) (F : PTm 1) : PTm 1 :=
  matrixAt A w (inst1 F (var 0)) (var 0)

ipra_subst pairing [subst_sum,subst_pos]
ipra_subst matrixAt [subst_table]

theorem program_at (A : Structure) (w : PTm 2) (F : PTm 1) (z : PTm n) :
    inst1 (matrixProgram A w F) z = matrixAt A w (inst1 F z) z := by
  change Syn.subst ![z] (matrixProgram A w F) = _
  simp only [matrixProgram,subst_matrixAt,subst_inst1,Syn.subst_var,Matrix.cons_val_zero]

theorem body_at (A : Structure) (w : PTm 2) (ℓ i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairingBody A w) ℓ (pos i j z) ≐
      qmul (inst2 w ℓ z) (coefficient A ℓ i j z) := by
  ipra_eval [pairingBody,pos,subst_qmul,subst_coefficient]
  exact qmul_congr (congrInst2 w (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

theorem cell_at (A : Structure) (w : PTm 2) (f i j z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i f) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] cell (matrixAt A w f z) i j ≐ pairing A w f i j z := by
  refine (SpreadNeighborPartMatrix.at_cell (cellBody A w) _ hi hj).eqTrans ?_
  ipra_eval [cellBody,subst_pairing]

#print axioms body_at
#print axioms cell_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
