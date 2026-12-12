import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCoordinates

/-! Organize the generating columns by initial vector or by power.
Both collections have integral coordinates in the selected basis. -/

set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open Primes (prime)
open RationalArithmetic (select_one select_zero)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalGaussianEmbedding (embed_congr)
open RationalPrimeValuation (nonzero value congr_value)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexedColumn (equal)
open TerminalIndexedLattice (walk subst_walk)
open TerminalIndexedMatrix (lift same sameRow)
open TerminalLocalMinor (test)
open TerminalLocalReplacement (replace subst_replace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fiberBody : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  cell (walk (fstT x) (sndT x) (fstT y) (var 1)) (var 0) (sndT y)

def fiber (X B m k : PTm n) := table fiberBody m m (pairT (pairT X B) (pairT m k))

ipra_subst fiber

theorem fiber_cell (X B m k i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (fiber X B m k) i j ≐ cell (walk X B m j) i k := by
  refine (table_lookup fiberBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [fiberBody]

theorem fiber_column (X B m k j : PTm n) (hk : Γ ⊢[PRAAx] lt k m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] equal (lift (fiber X B m k) m) (lift (walk X B m j) m) m j k := by
  unfold equal
  ipra_enter [hi] with [hk,hj] using [subst_fiber,subst_walk]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr (fiber_cell _ _ _ _ _ _ hi hj)).eqTrans
    (matrix_lookup _ _ _ _ _ hi hk).eqSymm)

private theorem swap (L X B m i j k : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] same (lift (replace L (walk X B m j) m i k) m)
      (lift (replace L (fiber X B m k) m i j) m) m := by
  unfold same sameRow
  ipra_enter [ha,hb] with [hj] using [subst_replace,subst_walk,subst_fiber]
  ipra_scope [a,b] sh Δ shifting [L,X,B,m,i,j,k]
  refine (matrix_lookup _ _ _ _ _ ha hb).eqTrans (Prf.eqTrans (embed_congr ?_)
    (matrix_lookup _ _ _ _ _ ha hb).eqSymm)
  refine (TerminalLocalReplacement.lookup _ _ _ _ _ _ _ ha hb).eqTrans
    (Prf.eqTrans ?_ (TerminalLocalReplacement.lookup _ _ _ _ _ _ _ ha hb).eqSymm)
  ipra_cases (eq_or_ne b i') as [yes,no] with [ha,hj]
  · exact (select_one _ _ _ (eqb_of_eq yes)).eqTrans
      ((fiber_cell X' B' m' k' a j' ha hj).eqSymm.eqTrans (select_one _ _ _ (eqb_of_eq yes)).eqSymm)
  · exact (select_zero _ _ _ (eqb_of_ne no)).eqTrans (select_zero _ _ _ (eqb_of_ne no)).eqSymm

private theorem fiber_test (p X B m i j k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] test p (basis p X B m) (fiber X B m k) m i j (-ZT.ofNat zero) := by
  unfold test
  ipra_enter [nz] with [hp,hj,hk]
  have h := swap (basis p X B m) X B m i j k hj
  have e := congr_value p _ _ hp nz (equal_det _ _ _ h)
  ipra_zle zsl ((replacement p X B m i j k hp hj hk).impE e.andE₁) with -ZT.toZ_eq e.andE₂

theorem fiber_integral (p X B m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] integralMatrix p (coords (basis p X B m) (fiber X B m k) m) m := by
  refine integral _ _ _ _ hp (nonsingular p X B m hp hn) ?_
  unfold tests line
  ipra_enter [_hi,hj] with [hp,hk] using [Fermat.subst_prime,subst_basis,subst_fiber,TerminalLocalMinor.subst_test]
  exact fiber_test _ _ _ _ _ _ _ hp hj hk

theorem power_integral (p X B m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integralMatrix p (coords (basis p X B m) (walk X B m j) m) m := by
  refine integral _ _ _ _ hp (nonsingular p X B m hp hn) ?_
  unfold tests line
  ipra_enter [_hi,hk] with [hp,hj] using [Fermat.subst_prime,subst_basis,subst_walk,TerminalLocalMinor.subst_test]
  exact replacement _ _ _ _ _ _ _ hp hj hk

#print axioms fiber_integral
#print axioms power_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
