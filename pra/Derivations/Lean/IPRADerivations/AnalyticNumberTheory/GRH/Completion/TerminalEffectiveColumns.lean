import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEffectivePrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalMinor

/-! Compare every transformed basis column to the effective lattice
using replacement determinants. The price test for the computed
conjugate uses the assigned table, without a rank or inverse input. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEffectiveColumns

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEffectivePrice (due subst_due transfer subst_request)
open TerminalEmbeddingCost (blend lift)
open TerminalIndexEffective (request allPrimes)
open TerminalIndexTable (row subst_row table)
open TerminalLocalCells (priced line price)
open TerminalLocalConjugation (program read conjugate)
open TerminalLocalMinor (test subst_test coordinate rank)
open TerminalLocalProfile (operator)
open TerminalLocalSingleRank (full)
open TerminalLocalSolver (solve)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h k r u : PTm 1) (G V : ZB)

def costs (p x B C m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    test (Syn.shift p) (Syn.shift B) (Syn.shift C) (Syn.shift m) (Syn.shift i) (var 0)
      (due s P τ h r u G V (Syn.shift i) (Syn.shift p) (Syn.shift x)))

ipra_subst costs [Syn.subst_shift,Syn.shift_subst,subst_test,subst_due]

def columns (p x B C m : PTm n) :=
  nonzero (determinant B m) ⋏ Fm.all (lt (var 0) (Syn.shift m) ⟶
    costs s P τ h r u G V (Syn.shift p) (Syn.shift x) (Syn.shift B) (Syn.shift C)
      (Syn.shift m) (var 0))

theorem priced_columns (p x B C m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (cap : Γ ⊢[PRAAx] le (request s P τ h p x) (row s P (τ*k) p x))
    (src : Γ ⊢[PRAAx] columns s P τ h r u G V p x B C m) :
    Γ ⊢[PRAAx] full B m ⋏ priced (copiesAt s r) (blend (table s P (τ*k)) G V (lift u)) P
      p m x (solve B C m) := by
  have nz := src.andE₁
  have prices := src.andE₂
  refine .andI (rank _ _ _ hp nz) ?_
  unfold priced
  ipra_enter [hi] with [nz,cap,hp] using
    [subst_costs,Fermat.subst_prime,subst_request,subst_row,subst_nonzero,subst_determinant]
  have c := prices.allOpen.wk.impE hi
  unfold line
  ipra_enter [hj] with [hi,nz,cap,hp,c] using
    [subst_costs,Fermat.subst_prime,subst_request,subst_row,subst_nonzero,subst_determinant]
  ipra_specialize c at var 0 as a with [hj] using [costs,subst_test,subst_due]
  have lower := coordinate _ _ _ _ _ _ _ hp nz hi hj a
  exact .impI (transfer s P τ h k r u G V _ _ _ _ cap.wk (lower.wk.impE Prf.hyp0))

def tests (A m : PTm 1) (B : PTm 2) (N x : PTm n) :=
  let z := Syn.shift x
  let X := operator (scalarAt A z) (scalarAt m z) (scalarAt P z)
  let b := inst2 B (var 0) z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    columns s P τ h r u G V (var 0) z b (product X b (scalarAt m z)) (scalarAt m z))

theorem checked {Δ : List (Fm PTm 1)} (A m : PTm 1) (B : PTm 2) (N : PTm 1)
    (support : Δ ⊢[PRAAx] allPrimes s P τ h k)
    (src : Δ ⊢[PRAAx] tests s P τ h r u G V A m B N (var 0)) :
    Δ ⊢[PRAAx] TerminalLocalSingleRank.tests (copiesAt s r)
      (blend (table s P (τ*k)) G V (lift u)) A m P B N (var 0) := by
  dsimp only [TerminalLocalSingleRank.tests]
  ipra_enter [hi,hp]
  have cap := support.allOpen.wk.wk.impE hp
  have cols := (src.allOpen.wk.wk.impE hi).impE hp
  rw [read]
  exact priced_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp cap cols

#print axioms priced_columns
#print axioms checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEffectiveColumns
