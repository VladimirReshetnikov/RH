import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianChartBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselLists

/-! # Building the four retained rank lists from split bases -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 29500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Analysis
open PairedDiscriminants (TraceList TraceLists ScanReference MomentParameters Cut RankLists)
open GaussianMatrixEnergy (KeyedTerms)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChartBasis

variable (D : ChartBasis (n+1)) (u : TraceList n) (S : ScanReference n) (a : MomentParameters n)
  (ℓ : PTm n) (mix : Bool) (c : Cut 2) (tag X : PTm 2) (N M z y q p r k f : PTm n)

def scanMaps :=
  let v := u.scan S a ℓ mix c tag X N M z y
  let K := RationalMatrixFamilies.PairScan.filter mix tag X one
  D.maps u.lattices u.terms K v.input (succ a.ρ) q p r k f

def scanTests :=
  let v := u.scan S a ℓ mix c tag X N M z y
  let K := RationalMatrixFamilies.PairScan.filter mix tag X one
  D.listTests u.lattices u.terms K v.rows v.input (succ a.ρ) q p r k f

theorem scan_reductions {G : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ok : Γ ⊢[PRAAx] u.lists S a ℓ mix c tag X N M z y G)
    (bases : Γ ⊢[PRAAx] D.scanTests u S a ℓ mix c tag X N M z y q p r k f) :
    Γ ⊢[PRAAx] u.reductions S a ℓ mix c tag X N M z y (target q p r k f)
      (D.scanMaps u S a ℓ mix c tag X N M z y q p r k f) :=
  reductions hq hp ok bases

end ChartBasis

structure ScanBases (n : ℕ) where
  realDiagonal : ChartBasis (n+1)
  imagDiagonal : ChartBasis (n+1)
  realMixed : ChartBasis (n+1)
  imagMixed : ChartBasis (n+1)

namespace ScanBases

variable (D : ScanBases n) (u : TraceLists n) (S : ScanReference n) (a : MomentParameters n)
  (ℓ M : PTm n) (c d : Cut 2) (v : KeyedTerms n) (q p r k f : PTm n)

def maps : RankLists n :=
  let make := fun (A : ChartBasis (n+1)) (t : TraceList n) mix e Y y =>
    A.scanMaps t S a ℓ mix e v.labels Y v.length M v.labelArg y q p r k f
  ⟨make D.realDiagonal u.realDiagonal false c v.real v.realArg,
    make D.imagDiagonal u.imagDiagonal false d v.imag v.imagArg,
    make D.realMixed u.realMixed true c v.real v.realArg,
    make D.imagMixed u.imagMixed true d v.imag v.imagArg⟩

def tests :=
  let test := fun (A : ChartBasis (n+1)) (t : TraceList n) mix e Y y =>
    A.scanTests t S a ℓ mix e v.labels Y v.length M v.labelArg y q p r k f
  test D.realDiagonal u.realDiagonal false c v.real v.realArg ⋏
    test D.imagDiagonal u.imagDiagonal false d v.imag v.imagArg ⋏
    test D.realMixed u.realMixed true c v.real v.realArg ⋏
    test D.imagMixed u.imagMixed true d v.imag v.imagArg

theorem reductions {G : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ok : Γ ⊢[PRAAx] u.tests S a ℓ M c d v G)
    (bases : Γ ⊢[PRAAx] D.tests u S a ℓ M c d v q p r k f) :
    Γ ⊢[PRAAx] u.reductions S a ℓ M c d v (ChartBasis.target q p r k f)
      (D.maps u S a ℓ M c d v q p r k f) := by
  have step (A : ChartBasis (n+1)) (t : TraceList n) (mix : Bool) (e : Cut 2) (Y : PTm 2) (y : PTm n) :=
    A.scan_reductions t S a ℓ mix e v.labels Y v.length M v.labelArg y q p r k f (G := G) hq hp
  exact .andI (step D.realDiagonal u.realDiagonal false c v.real v.realArg ok.andE₁.andE₁ bases.andE₁)
    (.andI (step D.imagDiagonal u.imagDiagonal false d v.imag v.imagArg ok.andE₂.andE₁.andE₁ bases.andE₂.andE₁)
      (.andI (step D.realMixed u.realMixed true c v.real v.realArg ok.andE₂.andE₂.andE₁.andE₁ bases.andE₂.andE₂.andE₁)
        (step D.imagMixed u.imagMixed true d v.imag v.imagArg ok.andE₂.andE₂.andE₂.andE₁ bases.andE₂.andE₂.andE₂)))

#print axioms reductions

end ScanBases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
