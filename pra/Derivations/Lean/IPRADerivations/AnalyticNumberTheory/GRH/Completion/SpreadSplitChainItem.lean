import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainTransport

/-! The references can be specified by indices. Pair each index
with its original orbit parameter to get a basis key. The local
test allows first vectors and last covectors to repeat. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension subst_dimension)
open SpreadKrylov (matrixItem columns reverseRows lastDual fixedLast intertwines composes
  firstWord placeKey rows word separatesAt subst_matrixItem subst_matrixList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure ChainList where
  U : PTm 3
  X : PTm 3
  R : PTm 3
  A : PTm 2
  V : PTm 2
  v : PTm 2
  F : PTm 2
  G : PTm 2
  byVector : PTm 2
  byPair : PTm 2
  localSize : PTm 2

namespace ChainList

def keyed (f : PTm 2) : PTm 2 := pairT (inst2 f (var 0) (var 1)) (var 1)

theorem keyed_at (f : PTm 2) (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (keyed f) i z ≐ pairT (inst2 f i z) z := by
  ipra_eval [keyed]

variable (c : ChainList)

def counts : Counts where
  U := c.U
  X := c.X
  R := c.R
  Y := chainTable c.F
  A := c.A
  b := SpreadKrylov.orbit c.U c.v
  h := levelTable c.F
  d := scalarTable c.F
  V := c.V
  S := keyed c.byVector
  ρ := keyed c.byPair
  v := c.v
  localSize := c.localSize
  size := tally (matrixCode blockDigits) (formCode blockDigits) blockDual

def item (p r k s d l t B i : PTm n) :=
  let N := dimension r k
  let L := r+r
  let z := placeKey c.V p N L t i
  let x := pairT i z
  let a := inst2 c.byVector zero z
  let b := inst2 c.byPair (word (rows c.U) p N x) z
  let basis := fun j => change c.F c.U c.X c.v p r k s d (inst2 c.G j z) l z (pairT j z)
  columns c.X c.v p N L z ⋏ reverseRows c.X c.A p N L z ⋏
  basis a ⋏ lastDual c.A c.U N L (pairT L z) (pairT a z) ⋏ basis b ⋏ basis i ⋏
  intertwines c.R (chainTable c.F) (chainTable c.F) p N (pairT b z) x ⋏
  composes c.R c.U p N (pairT b z) x ⋏ fixedLast c.R p N L x ⋏
  separatesAt c.R c.V (rows c.U) p N L t z B i

ipra_subst item [SpreadKrylov.subst_word,SpreadKrylov.subst_placeKey,
  SpreadKrylov.subst_columns,SpreadKrylov.subst_reverseRows,SpreadKrylov.subst_lastDual,
  SpreadKrylov.subst_intertwines,SpreadKrylov.subst_composes,SpreadKrylov.subst_fixedLast,
  SpreadKrylov.subst_separatesAt]

theorem matrix_item (p r k s d l t B i : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hl : Γ ⊢[PRAAx] lt l s) (h : Γ ⊢[PRAAx] c.item p r k s d l t B i) :
    let m := c.counts
    Γ ⊢[PRAAx] matrixItem m.U m.X m.R m.Y m.A m.b m.h m.d m.V m.S m.ρ m.v
      p (dimension r k) (r+r) r t B i := by
  dsimp only [item] at h
  ipra_rcases h as ⟨cols,rev,fst,dual,snd,cur,eq,mat,last,sep⟩
  let q := pairT (firstWord c.V p (dimension r k) t i) t
  have vec := chain_at_vector c.F c.U c.X c.v c.A p r k s d _ _ l q _ i pr hl cols rev fst dual cur
  have fit := chain_fitted c.F c.U c.X c.v p r k s d _ l q _ pr hl cols snd
  have rel := chain_relative c.F c.U c.X c.R c.v p r k s d _ _ l q _ i pr hl snd.andE₁ cur eq mat last
  dsimp only [counts,matrixItem,SpreadKrylov.centered,SpreadKrylov.baseAt]
  ipra_rw [keyed_at,keyed_at] using [SpreadKrylov.subst_atVector,SpreadKrylov.subst_fitted,
    SpreadKrylov.subst_relative]
  exact .andI vec (.andI (.andI fit rel) sep)

#print axioms matrix_item

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
