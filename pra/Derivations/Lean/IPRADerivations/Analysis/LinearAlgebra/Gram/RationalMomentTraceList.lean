import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentFilledRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentLocalReady
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairedRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairTermSelection

/-! # Generate the retained rows from a trace diagram and lattice lists

The lattice list supplies the map to the reference counts and a
decoder for the two word addresses. The argument of the decoder
contains the actual number of rows and the common scan input. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (guards)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixFamilies
open RationalLatticeBox (FrameLattices)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalSymmetricFactorization (symmetric positivePivots)

structure TraceList (n : ℕ) where
  diagram : TraceDiagram 2
  terms : PairScan.TermTable
  lattices : FrameLattices
  extra : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}

def MomentParameters.latticeMetric (a : MomentParameters n) (G : PTm n) :=
  symmetric G (two*a.f) ⋏ positivePivots G (two*a.f) ⋏ integerMatrix G (two*a.f) ⋏ le a.f a.b

namespace TraceList

variable (u : TraceList n) (S : ScanReference n) (a : MomentParameters n)
  (ℓ : PTm n) (mix : Bool) (c : Cut 2) (tag X : PTm 2) (N M z y : PTm n)

def base : RetainedRows n :=
  let K := PairScan.filter mix tag X one
  let F := (u.terms.program u.lattices K).list u.lattices
  ⟨u.diagram.output mix c K,F.project,(F.pairCode K).decoder,zero,u.extra⟩

def scan :=
  let w := (u.base mix c tag X).filled a mix c tag X
  w.program.scan (S.atCost a) a ℓ mix tag X N M z y

def retained : RetainedRows n :=
  let v := u.scan S a ℓ mix c tag X N M z y
  { u.base mix c tag X with decoderArg := pairT v.rows v.input }

def width :=
  let v := u.scan S a ℓ mix c tag X N M z y
  u.terms.spanSize u.lattices (PairScan.filter mix tag X one) v.rows v.input

def lists (G : PTm n) :=
  let w := (u.base mix c tag X).filled a mix c tag X
  let cfg := a.comparisonData mix ℓ a.cost
  u.terms.checks u.lattices S.source mix tag X one w.program.label w.program.d
    (identityMat a.m) a.m M N z y zero (pairT cfg w.extra) S.length S.arg G a.b (succ a.ρ) a.f

theorem projection {G : PTm n} (h : Γ ⊢[PRAAx] a.clocks)
    (metric : Γ ⊢[PRAAx] a.latticeMetric G)
    (ok : Γ ⊢[PRAAx] u.lists S a ℓ mix c tag X N M z y G)
    (bound : Γ ⊢[PRAAx] le (u.width S a ℓ mix c tag X N M z y) S.width) :
    let v := u.scan S a ℓ mix c tag X N M z y
    let w := (u.retained S a ℓ mix c tag X N M z y).filled a mix c tag X
    Γ ⊢[PRAAx] S.source.projection w.program.label w.program.d w.project w.decoder
      v.rows S.length v.input S.arg w.decoderArg S.width (succ a.ρ) a.b a.f := by
  intro v w
  have range := h.andE₁.andE₁
  have hb := (guards _ _ _ _ _ _ _ range).andE₁
  have frame := PairScan.frame_tests_of_words metric.andE₁ metric.andE₂.andE₁
    metric.andE₂.andE₂.andE₁ hb metric.andE₂.andE₂.andE₂ (Common.one_le_succ _)
    range.andE₂.andE₂.andE₂.andE₁ range.andE₂.andE₁
    (PairScan.TermTable.realized_of_checks ok bound)
  exact PairScan.frame_projection frame

def mixed (G : PTm n) (w : TraceDiagram.Mixed (n+1)) :=
  let v := u.scan S a ℓ true c tag X N M z y
  u.lists S a ℓ true c tag X N M z y G ⋏
    u.diagram.mixedRows c (PairScan.filter true tag X one) v.rows v.input w

def paired (G : PTm n) (w : TraceDiagram.PairedRows (n+1)) :=
  let v := u.scan S a ℓ false c tag X N M z y
  u.lists S a ℓ false c tag X N M z y G ⋏
    u.diagram.pairedRows c (PairScan.filter false tag X one) v.rows v.input ℓ w

theorem diagrams_of_mixed {G : PTm n} {w : TraceDiagram.Mixed (n+1)}
    (h : Γ ⊢[PRAAx] (a.counted S).localParameters.ready (identityMat a.m))
    (metric : Γ ⊢[PRAAx] a.latticeMetric G)
    (bound : Γ ⊢[PRAAx] le (u.width S a ℓ true c tag X N M z y) S.width)
    (ok : Γ ⊢[PRAAx] u.mixed S a ℓ c tag X N M z y G w) :
    Γ ⊢[PRAAx] (u.retained S a ℓ true c tag X N M z y).diagrams S a ℓ true c tag X N M z y := by
  let v := u.scan S a ℓ true c tag X N M z y
  exact .andI (u.projection S a ℓ true c tag X N M z y h.andE₂.andE₂.andE₁
    metric ok.andE₁ bound)
    (u.diagram.ranked_table (s := (a.counted S).localParameters) c (PairScan.filter true tag X one) v.rows M N z y zero
      (a.comparisonData true ℓ a.cost) u.extra w h ok.andE₂)

theorem diagrams_of_paired {G : PTm n} {w : TraceDiagram.PairedRows (n+1)}
    (h : Γ ⊢[PRAAx] (a.counted S).localParameters.ready (identityMat a.m))
    (metric : Γ ⊢[PRAAx] a.latticeMetric G)
    (bound : Γ ⊢[PRAAx] le (u.width S a ℓ false c tag X N M z y) S.width)
    (ok : Γ ⊢[PRAAx] u.paired S a ℓ c tag X N M z y G w) :
    Γ ⊢[PRAAx] (u.retained S a ℓ false c tag X N M z y).diagrams S a ℓ false c tag X N M z y := by
  let v := u.scan S a ℓ false c tag X N M z y
  exact .andI (u.projection S a ℓ false c tag X N M z y h.andE₂.andE₂.andE₁
    metric ok.andE₁ bound)
    (u.diagram.paired_table (s := (a.counted S).localParameters) c (PairScan.filter false tag X one) v.rows M N z y zero
      (a.comparisonData false ℓ a.cost) u.extra ℓ w h ok.andE₂)

#print axioms projection
#print axioms diagrams_of_mixed
#print axioms diagrams_of_paired

end TraceList

end LeanProofs.IPRA.Analysis.PairedDiscriminants
