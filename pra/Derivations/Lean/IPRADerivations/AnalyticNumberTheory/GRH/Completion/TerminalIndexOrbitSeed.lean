import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMinors

/-! The initial vector is the first column of the local solver,
normalized as rational entries. Only replacements by the first
column of D are needed for integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalLocalMinor (test subst_test coordinate)
open TerminalLocalSolver (solve)
open private pay from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMinors

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seedBody : PTm 3 := multiply scalarOne (cell (var 2) (var 0) zero)
def seed (B D m : PTm n) := table seedBody m m (solve B D m)

def minors (p B D m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ test (Syn.shift p) (Syn.shift B) (Syn.shift D)
    (Syn.shift m) (var 0) zero (-ZT.ofNat zero))

ipra_subst seed
ipra_subst minors [subst_test,Syn.subst_shift,Syn.shift_subst]

theorem read_seed (B D m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (seed B D m) i j ≐ multiply scalarOne (cell (solve B D m) i zero) := by
  refine (table_lookup seedBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [seedBody]

theorem seed_integral (p B D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m))
    (t : Γ ⊢[PRAAx] minors p B D m) :
    Γ ⊢[PRAAx] integralMatrix p (seed B D m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,hn,t] using [Fermat.subst_prime,subst_nonzero,
    subst_determinant,subst_seed,subst_minors]
  ipra_scope [i,j] sh Δ shifting [p,B,D,m]
  ipra_specialize t at i as s with [hi] using [minors,subst_test]
  have e := coordinate p' B' D' m' i zero (-ZT.ofNat zero) hp hn hi
    (le_trans (Common.one_le_succ i) hi) s
  exact TerminalLocalCoefficient.transfer _ (read_seed _ _ _ i j hi hj)
    (TerminalWeightedLocal.congr _ (TerminalLocalDirections.ratio_one _).eqSymm
      (.eqRefl _) (pay _ _ _ hp e))

#print axioms seed_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
