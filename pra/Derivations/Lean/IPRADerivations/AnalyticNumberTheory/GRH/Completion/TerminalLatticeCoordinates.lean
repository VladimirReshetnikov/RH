import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeReplacement

/-! Convert replacement tests to an integral coordinate table for
a whole rational matrix. Normalizing after solving keeps the
denominator predicate valid even on zero coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 235000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalIndexSplit (dilate dilate_entry)
open TerminalIndexedMatrix (lift same mul trans compose refl)
open TerminalLocalMinor (test subst_test coordinate)
open TerminalLocalSolver (solve)
open private pay from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMinors

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coords (L D m : PTm n) := dilate scalarOne (solve L D m) m

ipra_subst coords

theorem normalized (L D m : PTm n) :
    Γ ⊢[PRAAx] same (lift (solve L D m) m) (lift (coords L D m) m) m :=
  RationalMatrixDilation.dilate_one (solve L D m) m

theorem solved (p L D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant L m)) :
    Γ ⊢[PRAAx] same (lift D m) (mul (lift L m) (lift (coords L D m) m) m) m := by
  have h := RationalFirstColumnSolver.solved L D m (TerminalLocalMinor.rank p L m hp hn)
  have e := compose (refl (lift L m) m) (normalized (Γ := Γ) L D m)
  exact trans (RationalSquareComposition.symm h) e

def line (p L D m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ test (Syn.shift p) (Syn.shift L) (Syn.shift D)
    (Syn.shift m) (Syn.shift i) (var 0) (-ZT.ofNat zero))

def tests (p L D m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ line (Syn.shift p) (Syn.shift L) (Syn.shift D)
    (Syn.shift m) (var 0))

ipra_subst line [subst_test,Syn.shift_subst,Syn.subst_shift]
ipra_subst tests [subst_line,Syn.shift_subst,Syn.subst_shift]

theorem integral (p L D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant L m)) (t : Γ ⊢[PRAAx] tests p L D m) :
    Γ ⊢[PRAAx] integralMatrix p (coords L D m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,hn,t] using [Fermat.subst_prime,subst_nonzero,
    subst_determinant,subst_coords,subst_tests]
  ipra_scope [i,j] sh Δ shifting [p,L,D,m]
  ipra_specialize t at i as row with [hi] using [tests,subst_line]
  ipra_specialize row at j as v with [hj] using [line,subst_test]
  have e := coordinate p' L' D' m' i j (-ZT.ofNat zero) hp hn hi hj v
  exact TerminalLocalCoefficient.transfer _ (dilate_entry scalarOne (solve L' D' m') m' i j hi hj)
    (TerminalWeightedLocal.congr _ (TerminalLocalDirections.ratio_one _).eqSymm
      (.eqRefl _) (pay _ _ _ hp e))

#print axioms solved
#print axioms integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
