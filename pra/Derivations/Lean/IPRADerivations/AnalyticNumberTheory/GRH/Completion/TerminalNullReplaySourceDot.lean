import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceSum

/-! Read each block entry as a function of its site, label, and
ordinal in the replayed basis. The other row selections disappear. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open MinorSubst (address subst_address)
open HeckeColengthResidueMatrixProductFold (matrixCellSum subst_matrixCellSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def oneRow (b : PTm n) := sequence (var 1) one b
ipra_subst oneRow

def vector (x N m s b : PTm n) := input x N m s (oneRow b) one
ipra_subst vector

theorem vector_at (x N m s b a : PTm n) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] cell (vector x N m s b) a zero ≐ entry x (address N m s b a) := by
  refine (input_at x N m s (oneRow b) one a zero ha (le_refl _)).eqTrans ?_
  have e : Γ ⊢[PRAAx] entry (oneRow b) zero ≐ b := by
    refine (sequence_decode (var 1) (x := b) (le_refl one)).eqTrans ?_
    ipra_eval []
  ipra_rw [e] using [subst_entry,subst_address]

def dot (p F S H Y x N m s b k : PTm n) :=
  matrixCellSum (liftPacket p F S H) (liftTensor p F H) Y (vector x N m s b) m k zero
ipra_subst dot

theorem block_at (p F S H Y x N m s R h k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] lt k h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (block p F S H Y x N m s R h) k j ≐ dot p F S H Y x N m s (entry R j) k := by
  refine (dot_dims_exact _ _ _ _ _ _ _ _ _ hk hj).eqTrans
    (Prf.eqTrans ?_ (row_as_sum _ _ _ _ _ _ _ (lift_positive p F S H hp)))
  apply dot_congr_cells
  unfold dotCells
  ipra_enter [ha] with [hj] using [subst_cell,subst_input,subst_vector,subst_entry]
  exact .andI (.eqRefl _) ((input_at _ _ _ _ _ _ _ _ ha hj).eqTrans (vector_at _ _ _ _ _ _ ha).eqSymm)

#print axioms vector_at
#print axioms block_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
