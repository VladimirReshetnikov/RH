import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentUpperRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRankTable
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRetainedRows

/-! # Fill the retained rows from one list of cuts

A term's two norm bounds are tested only at its own cut. Generation
of a pair reads the cuts at the two addresses supplied by the filter
and uses the same clock values for both. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open MomentParameters (fill rowValues)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixFamilies

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ScanReference.atCost (S : ScanReference n) (a : MomentParameters n) :=
  { S with normalizer := a.cost }

def MomentParameters.counted (a : MomentParameters n) (S : ScanReference n) :=
  { a with P := S.width*S.classes }

namespace RetainedRows

variable (u : RetainedRows n) (S : ScanReference n) (a : MomentParameters n)
  (ℓ : PTm n) (mixed : Bool) (c : Cut 2) (tag X : PTm 2) (N M z y : PTm n)

def filled : RetainedRows n :=
  { u with pair := fill c (PairScan.filter mixed tag X one) u.pair
           extra := rowValues a.k a.f a.level a.N u.extra }

def diagrams :=
  let w := u.filled a mixed c tag X
  let v := w.program.scan (S.atCost a) a ℓ mixed tag X N M z y
  S.source.projection w.program.label w.program.d w.project w.decoder v.rows S.length v.input S.arg
      w.decoderArg S.width (succ a.ρ) a.b a.f ⋏
    (if mixed then w.pair.rankedTable v.rows v.input
      else w.pair.sameTable v.rows v.input (pw ℓ (two*a.f)))

theorem filled_tests (h : Γ ⊢[PRAAx] a.clocks) (price : Γ ⊢[PRAAx] a.paid)
    (count : Γ ⊢[PRAAx] le (S.width*S.classes*a.C) a.identityAmount)
    (norms : Γ ⊢[PRAAx] (a.counted S).prices c X one one (identityMat a.m) M N y zero zero)
    (rows : Γ ⊢[PRAAx] u.diagrams S a ℓ mixed c tag X N M z y) :
    Γ ⊢[PRAAx] (u.filled a mixed c tag X).tests (S.atCost a) a ℓ mixed tag X N M z y := by
  let K := PairScan.filter mixed tag X one
  let w := u.filled a mixed c tag X
  let v := w.program.scan (S.atCost a) a ℓ mixed tag X N M z y
  let t := a.counted S
  let cfg := a.comparisonData mixed ℓ a.cost
  have matched : Γ ⊢[PRAAx] t.scanMatches mixed c w.pair K v.rows v.input y := by
    cases mixed
    · exact t.scan_diagonal c K u.pair v.rows M N (identityMat a.m) z y zero cfg u.extra
    exact t.scan_mixed c K u.pair v.rows M N (identityMat a.m) z y zero cfg u.extra
      (t.rank_guard c K u.pair v.rows M N (identityMat a.m) z y zero cfg u.extra rows.andE₂)
  have check := MomentParameters.table_of_matches (mix := mixed) (tag := tag) (p := w.pair)
    (z := z) (x := pairT cfg w.extra) norms
  simp only [ite_self] at check
  refine .andI rows.andE₁ (.andI ?_ (t.upper_sizes h price count (check matched)))
  cases mixed
  · exact rows.andE₂
  exact PairRow.mixed_of_ranked rows.andE₂

#print axioms filled_tests

end RetainedRows

end LeanProofs.IPRA.Analysis.PairedDiscriminants
