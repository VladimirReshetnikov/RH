import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartBalances
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnLatticeComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitAddress
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformDistance

/-! # A lattice comparison at arbitrary precision

The exact balance equations use only the selected chart records.
One table supplies the signed weights for every residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 26700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open PackedRectangle
open RationalFiniteSum (near subst_near)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B W : PTm 2} {p a m h L x i r w T : PTm n}

def tableBalances (F G B W : PTm 2) (p a m h L x w : PTm n) :=
  let b := pieceLimit (Syn.shift p) (Syn.shift a) (Syn.shift m)
  Fm.all (lt (var 0) (Syn.shift L * b) ⟶
    chartBalances F G B W (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
      (Syn.shift L) (Syn.shift x) (quo (var 0) b) (rem (var 0) b) (Syn.shift w))

ipra_subst tableBalances [Syn.shift_subst,Syn.subst_shift,subst_pieceLimit,subst_chartBalances,subst_ap2]

theorem matchedCells_of_balances (H : PTm 2) (u R t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (central : Γ ⊢[PRAAx] centralUnits W (pw p (signatureDepth a m h)) m w)
    (b : Γ ⊢[PRAAx] chartBalances F G B W p a m h L x i r w) :
    Γ ⊢[PRAAx] matchedCells F G B deepLifts (listedWeights H W) p a m L x (keyCount p a m h)
      (listedLiftArgs p a m h) (listedArgs L (readingContext p a m h u R t) w) i r T := by
  unfold matchedCells
  ipra_enter [hj,hit] with [hp,ht,tab,hi,central,b] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_centralUnits,subst_signatureDepth,subst_chartBalances,subst_size,subst_pieceModulus,subst_chartHit,
    subst_pieceResidue,subst_fstT,subst_near,subst_cellMass,subst_standardMass,subst_orbitMinimum,
    subst_keyCount,subst_listedLiftArgs,subst_listedArgs,subst_readingContext,subst_ap2]
  ipra_scope j _ _ shifting [u,R,t]
  exact near.of_eq ht (chartBalances.mass H u' R' t' hp tab hi central b hj hit)

theorem tableBalances.comparison (H : PTm 2) (u R t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (central : Γ ⊢[PRAAx] centralUnits W (pw p (signatureDepth a m h)) m w)
    (b : Γ ⊢[PRAAx] tableBalances F G B W p a m h L x w) :
    Γ ⊢[PRAAx] latticeComparison F G B deepLifts (listedWeights H W) p a m L x (keyCount p a m h)
      (listedLiftArgs p a m h) (listedArgs L (readingContext p a m h u R t) w) T := by
  unfold latticeComparison
  ipra_enter [hi] with [hp,ht,tab,central] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_centralUnits,subst_signatureDepth,subst_pieceLimit,subst_matchedCells,subst_keyCount,
    subst_listedLiftArgs,subst_listedArgs,subst_readingContext,subst_ap2]
  ipra_scope k _ _ shifting [u,R,t]
  exact matchedCells_of_balances H u' R' t' hp ht tab (splitRow_lt hi) central (b.allOpen.wk.impE hi)

#print axioms matchedCells_of_balances
#print axioms tableBalances.comparison

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
