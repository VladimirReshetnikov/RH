import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntryProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftChecks

/-! # Carry an index on the original test rows to the computed side -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalImageLattice (basis solve)
open RationalIntegralBlocks (integer_vcat)
open RationalIntegralSplitting.Adapted (extraCoords extra_contains)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H M f K q : PTm n} {a : EntryIndex n}

def carry (l : TraceLift n) (x : CutData n) (s : TracePair n)
    (H U V M f j q : PTm n) (a : EntryIndex n) : EntryIndex n :=
  let b := s.v*(two*f)
  let e := two*(two*f)
  let J := vcatMat l.A l.C l.a b l.m
  let S := basis J l.X (l.a+b) l.m b M
  let E := forms H (s.tests (two*f)) b e
  let Q := extraCoords (matSub U V b b) E b e (matMul l.F S b b b) b b
  let y := l.side x s H U V M f j
  let z := a.extract (l.m+l.k) f q
  let t := z.transform (vcatMat l.X l.Z l.m l.k b) e (l.m+l.k) b
  .factor ((t.transform S e b b).transform Q e b y.cut.q)

theorem index (l : TraceLift n) (x : CutData n) (s : TracePair n) (U V j : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (rows : Γ ⊢[PRAAx] l.testRows s H f K)
    (ok : Γ ⊢[PRAAx] a.check l.R (l.m+l.k) f q) :
    let y := l.side x s H U V M f j
    Γ ⊢[PRAAx] (l.carry x s H U V M f j q a).check y.entries y.cut.q f q := by
  intro y
  let b := s.v*(two*f)
  let e := two*(two*f)
  let J := vcatMat l.A l.C l.a b l.m
  let S := basis J l.X (l.a+b) l.m b M
  have ix := rows.andE₁
  have iz := rows.andE₂.andE₁
  have base := (solve ix hm (le_refl (RationalIntegralProjection.rank J (l.a+b) l.m))).andE₁
  have aux := (extra_contains (Γ := Γ) (matSub U V b b) (forms H (s.tests (two*f)) b e)
    b e (matMul l.F S b b b) b b).andE₁
  have initial := EntryIndex.check_extract l.R (l.m+l.k) ok
  have columns := EntryFactor.check_transform initial (integer_vcat ix iz)
  exact EntryFactor.check_transform (EntryFactor.check_transform columns base) aux

#print axioms index

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift
