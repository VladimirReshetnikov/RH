import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadCells

/-! Each determinant term preserves precision by the product bound on the live matrix entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)
open GaussianScalarDeterminant (factorBody factorData subst_factorData factor_body_at)

def stableRow (q F d A B m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    stable (Syn.shift q) (Syn.shift F) (Syn.shift d)
      (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (Syn.shift i) (var 0)))
ipra_subst stableRow [Syn.subst_shift,Syn.shift_subst,subst_stable,subst_cell]

def stableCells (q F d A B m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    stableRow (Syn.shift q) (Syn.shift F) (Syn.shift d)
      (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))
ipra_subst stableCells [Syn.subst_shift,Syn.shift_subst,subst_stableRow]

theorem stable_cell_at (q F d A B m i j : PTm n)
    (h : Γ ⊢[PRAAx] stableCells q F d A B m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] stable q F d (cell A i j) (cell B i j) := by
  have r : Γ ⊢[PRAAx] stableRow q F d A B m i := by
    ipra_elim h at i with [hi] using [stableCells,subst_stableRow]
  ipra_elim r at j with [hj] using [stableRow,subst_stable,subst_cell]

theorem stable_word (p k F S H K d A B m w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) (hkK : Γ ⊢[PRAAx] le k (succ K))
    (room : Γ ⊢[PRAAx] lt (m*d) F)
    (h : Γ ⊢[PRAAx] stableCells (pw p k) F d A B m) :
    Γ ⊢[PRAAx] stable (pw p k) F (m*d) (liftedProduct factorBody p F S H m (factorData A m w))
      (liftedProduct factorBody p F S K m (factorData B m w)) := by
  ipra_rw [← constant_bound m d] using [subst_stable]
  refine stable_fold _ _ _ _ _ _ _ _ _ _ _ _ _ hp hkH hkK
    (lt_congr (constant_bound _ _).eqSymm (.eqRefl _) room) ?_
  ipra_enter [hi] with [h] using [subst_factorData,subst_stableCells]
  ipra_scope i sh Δ shifting [p,k,F,d,A,B,m,w]
  ipra_rw [factor_body_at A' m' w' i,factor_body_at B' m' w' i] using [subst_stable]
  exact stable_cell_at _ _ _ _ _ _ _ _ h (digit_bound _ _ _ hi) hi

#print axioms stable_cell_at
#print axioms stable_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
