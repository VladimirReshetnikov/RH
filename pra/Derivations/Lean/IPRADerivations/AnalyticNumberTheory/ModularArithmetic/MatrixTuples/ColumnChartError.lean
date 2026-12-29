import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnChartPoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIntegral
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformError

/-! # Comparing each chart with the weighted mass of its samples

The two computations within a chart have unrelated lengths.
One visits the original samples. The other visits every deep cell
with a common table of values. Only their totals need to be close. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open PackedRectangle (chartIndicator chartInput chartPointArgs subst_chartPointArgs
  chartSupport chartIntegral chartIntegral_eq coarseIntegral pieceLimit subst_pieceLimit
  pieceModulus subst_pieceModulus splitIntegrals size subst_size)
open RationalFiniteFubini (column subst_column column_sum_at)
open RationalWeightedFubini (weighted)
open RationalFiniteSum (sum subst_sum near subst_near uniformError)
open RationalIncidence (entries)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D G B K W : PTm 2}
  {p a m L x N y w u C X T v : PTm n}

def chartMass (F G B K W : PTm 2) (p a m L x N y w X v : PTm n) :=
  column (weighted (entries (chartIndicator F G B) (chartInput K)) W) v N
    (pairT (chartPointArgs p a m L x y X) w)

def chartValue (F D G B : PTm 2) (p a m L x u C X v : PTm n) :=
  let b := pieceLimit p a m
  sum (chartTerms F D G B) (size (pieceModulus p a) m m)
    (chartArgs p a m L x u C X (quo v b) (rem v b))

ipra_subst chartMass [subst_column,subst_pairT,subst_chartPointArgs]
ipra_subst chartValue [subst_sum,subst_size,subst_pieceModulus,subst_chartArgs,subst_ap2,
  subst_pieceLimit]

def chartError (F D G B K W : PTm 2) (p a m L x N y w u C X T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L * pieceLimit (Syn.shift p) (Syn.shift a) (Syn.shift m)) ⟶
    near (chartMass F G B K W (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L) (Syn.shift x)
        (Syn.shift N) (Syn.shift y) (Syn.shift w) (Syn.shift X) (var 0))
      (chartValue F D G B (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L) (Syn.shift x)
        (Syn.shift u) (Syn.shift C) (Syn.shift X) (var 0)) (Syn.shift T))

ipra_subst chartError [Syn.shift_subst,Syn.subst_shift,subst_pieceLimit,subst_near,
  subst_chartMass,subst_chartValue]

theorem chartError.atIndex (e : Γ ⊢[PRAAx] chartError F D G B K W p a m L x N y w u C X T)
    (hv : Γ ⊢[PRAAx] lt v (L * pieceLimit p a m)) :
    Γ ⊢[PRAAx] near (chartMass F G B K W p a m L x N y w X v)
      (chartValue F D G B p a m L x u C X v) T := by
  ipra_elim e at v with [hv] using [chartError,subst_pieceLimit,subst_near,subst_chartMass,subst_chartValue]

theorem chartError.sum (ht : Γ ⊢[PRAAx] le one T)
    (e : Γ ⊢[PRAAx] chartError F D G B K W p a m L x N y w u C X (succ (L * pieceLimit p a m) * T)) :
    Γ ⊢[PRAAx] near (chartIntegral F G B K W p a m L x N y w X) (splitSum F D G B p a m L x u C X) T := by
  apply uniformError.bound ht
  unfold uniformError
  ipra_enter [hv] with [e] using [subst_chartError,subst_pieceLimit,subst_near,subst_inst2,
    subst_pairT,subst_chartPointArgs,subst_splitArgs]
  ipra_scope v _ _ shifting [p,a,m,L,x,u,C,X]
  exact near.congr (column_sum_at _ _ _ _).eqSymm
    ((splitPointTerms_at F D G B p' a' m' L' x' u' C' X' v).eqTrans
      (splitPoint_chart F D G B p' a' m' L' x' u' C' X' _ _)).eqSymm (chartError.atIndex e hv)

theorem chartError.bound (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (cover : Γ ⊢[PRAAx] chartSupport F G B K p a m L x N y)
    (e : Γ ⊢[PRAAx] chartError F D G B K W p a m L x N y w u C X (succ (L * pieceLimit p a m) * T)) :
    Γ ⊢[PRAAx] near (coarseIntegral K W p m N y w X) (splitSum F D G B p a m L x u C X) T := by
  exact near.congr (chartIntegral_eq W w X hp tab cover) (.eqRefl _) (chartError.sum ht e)

#print axioms chartError.atIndex
#print axioms chartError.sum
#print axioms chartError.bound

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
