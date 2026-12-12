import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMinimum

/-! Nonsingularity and all Cramer inequalities follow from the scan.
These conclusions require only the original basis to be nonsingular.
No integrality or rank assumptions on the action X are used. -/

set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianTranslatedNonconstant (recode_congr)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalPrimeValuation (nonzero value congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open TerminalIndexedLattice (walk)
open TerminalIndexedMatrix (lift same)
open TerminalLocalMinor (test)
open TerminalLocalReplacement (replace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem equal_det (A B m : PTm n) (h : Γ ⊢[PRAAx] same (lift A m) (lift B m) m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) (determinant B m) := by
  have c : Γ ⊢[PRAAx] scalarCellsEqual (lift A m) (lift B m) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi,hj] with [h]
    exact equal_values_of_recode_equal _ _ (recode_congr (TerminalIndexedMatrix.get h hi hj))
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding A m).eqTrans
    ((scalar_det_congr _ _ _ c).eqTrans (determinant_embedding B m).eqSymm))

theorem nonsingular (p X B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (basis p X B m) m) := by
  have e := equal_det _ _ _ (anchor (Γ := Γ) X B m)
  have h := (congr_value p _ _ hp hn e).andE₁
  exact valid X B m (RationalArgmin.selected (PTm.toPR scoreBody) (limit m) (input p X B m)) h

theorem replacement (p X B m i j k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] test p (basis p X B m) (walk X B m j) m i k (-ZT.ofNat zero) := by
  unfold test
  ipra_enter [nz] with [hp,hj,hk]
  let u := index p X B m
  have e := equal_det _ _ _ (changed X B m u i j k hj hk)
  have c := congr_value p _ _ hp nz e
  have t := minimal p X B m (insert m u i j k) (inside m u i j k hj hk) c.andE₁
  unfold volume at t
  have c_eq := c.andE₂
  change _ ⊢[PRAAx] ZT.eq (value p (determinant (pool X B m (insert m u i j k)) m))
    (value p (determinant (replace (basis p X B m) (walk X B m j) m i k) m)) at c_eq
  ipra_zle zsl t with -ZT.toZ_eq c_eq

#print axioms nonsingular
#print axioms replacement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
