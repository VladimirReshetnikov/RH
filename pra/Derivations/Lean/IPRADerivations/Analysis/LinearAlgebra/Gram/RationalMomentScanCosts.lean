import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullPairTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocatedSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanRouting

/-! # Computing a coordinate scan from the reference moments

The positive pairing filter fixes the entire index set. Its three
coordinates give the output and the two matrix terms. The reference
comparison bounds the label counts, and the computed rate program
pays for the retained rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (Reference)
open LeanProofs.IPRA.Foundations.FilteredTriples (count data out row col)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairData (Scan)
open MomentParameters (baseRates validRows)

structure ScanReference (n : ℕ) where
  source : Reference
  length : PTm n
  arg : PTm n
  width : PTm n
  classes : PTm n
  normalizer : PTm n

structure CoordinateRows (n : ℕ) where
  d : PTm 2
  size : PTm 2
  rank : PTm 2
  label : PTm 2
  firstGauge : PTm 2
  secondGauge : PTm 2
  project : PTm 2
  decoder : PTm 2
  decoderArg : PTm n
  extra : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ScanReference.valid (S : ScanReference n) (a : MomentParameters n) :=
  le one S.width ⋏ S.source.moments S.length S.arg (succ a.ρ)
    (pw a.b (a.k*a.f)) S.normalizer S.classes

namespace CoordinateRows

variable (u : CoordinateRows n) (S : ScanReference n) (a : MomentParameters n)
  (ℓ : PTm n) (mixed : Bool) (tag X : PTm 2) (N M z y : PTm n)

def program : PairData :=
  let F := PairScan.filter mixed tag X one
  ⟨baseRates mixed u.d u.size u.rank PairScan.config, u.label, out F, PairScan.piece F tag,
    row F, col F, u.firstGauge, u.secondGauge⟩

def scan : Scan n :=
  let F := PairScan.filter mixed tag X one
  let c := a.comparisonData mixed ℓ S.normalizer
  let t := PairScan.payload (identityMat a.m) a.m z y zero (pairT c u.extra)
  ⟨u.program mixed tag X, count F M N t, pw (succ a.ρ) (num 3)+one, S.width*S.classes,
    S.normalizer, pw a.b (a.k*a.f), data M N t⟩

def checks :=
  let p := u.scan S a ℓ mixed tag X N M z y
  S.source.projection u.label u.d u.project u.decoder p.rows S.length p.input S.arg
      u.decoderArg S.width (succ a.ρ) a.b a.f ⋏
    validRows mixed u.d u.size u.rank u.label p.rows p.input ⋏
    p.program.verified X (identityMat a.m) a.m p.rows p.size p.scale p.input y

theorem full (K : PTm n) (h : Γ ⊢[PRAAx] a.clocks) (price : Γ ⊢[PRAAx] a.paid)
    (hl : Γ ⊢[PRAAx] le one ℓ) (ref : Γ ⊢[PRAAx] S.valid a)
    (ok : Γ ⊢[PRAAx] u.checks S a ℓ mixed tag X N M z y) :
    Γ ⊢[PRAAx] (u.scan S a ℓ mixed tag X N M z y).full mixed tag X a.m N M K z y
      (a.leftCost mixed ℓ) (a.rightCost mixed) := by
  let F := PairScan.filter mixed tag X one
  let c := a.comparisonData mixed ℓ S.normalizer
  let t := PairScan.payload (identityMat a.m) a.m z y zero (pairT c u.extra)
  have cfg := PairScan.config_at (Γ := Γ) M N (identityMat a.m) a.m z y zero c u.extra
  have costs := a.coordinate_costs (mixed := mixed) (W := S.normalizer) h price hl cfg ok.andE₂.andE₁
  have range := h.andE₁.andE₁
  have hb := (a.base_room h).andE₁
  let p := u.scan S a ℓ mixed tag X N M z y
  have proj : Γ ⊢[PRAAx] S.source.projection u.label p.program.rates.d u.project u.decoder
      p.rows S.length p.input S.arg u.decoderArg S.width (succ a.ρ) a.b a.f := by
    cases mixed <;> exact ok.andE₁
  refine .andI (Reference.bounds (Common.one_le_succ _) range.andE₂.andE₁
    h.andE₂.andE₂.andE₁ hb range.andE₂.andE₂.andE₂.andE₁ ref.andE₁ ref.andE₂ proj
    (PairScan.coverage F M N t) costs) ?_
  have rows := PairScan.routing (Γ := Γ) (u.program mixed tag X) mixed tag X one (identityMat a.m)
    a.m N M z y zero (pairT c u.extra)
  refine PairData.select_routes K ok.andE₂.andE₂ rows (.allI ?_)
  rw [SumTactics.inst2_one]
  exact le_refl _

#print axioms full

end CoordinateRows

end LeanProofs.IPRA.Analysis.PairedDiscriminants
