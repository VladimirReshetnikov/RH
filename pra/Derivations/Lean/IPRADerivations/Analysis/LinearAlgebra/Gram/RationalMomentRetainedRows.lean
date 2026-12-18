import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCoordinateNorms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentScanCosts

/-! # Discriminant row programs for a coordinate scan

All six numeric fields of the row program are read from the same
pair of cuts. The discriminant and gain comparisons imply the
required rate conditions, and the two local size tests verify the
selected matrix pair. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
  (mixedData sameData subst_sameData)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixFamilies

structure RetainedRows (n : ℕ) where
  pair : PairRow 2
  project : PTm 2
  decoder : PTm 2
  decoderArg : PTm n
  extra : PTm n

namespace RetainedRows

variable {n : ℕ} {Γ : List (Fm PTm n)} (u : RetainedRows n) (S : ScanReference n)
  (a : MomentParameters n) (ℓ : PTm n) (mixed : Bool) (tag X : PTm 2) (N M z y : PTm n)

def program : CoordinateRows n :=
  let p := u.pair
  let k := quo p.k two
  ⟨pw p.disc k,pw p.T p.k,p.rank,p.tag,pw p.first k,pw p.second k,
    u.project,u.decoder,u.decoderArg,u.extra⟩

def tests :=
  let v := u.program.scan S a ℓ mixed tag X N M z y
  let p := v.program
  S.source.projection u.program.label u.program.d u.project u.decoder v.rows S.length v.input S.arg
      u.decoderArg S.width (succ a.ρ) a.b a.f ⋏
    (if mixed then u.pair.mixedTable v.rows v.input
      else u.pair.sameTable v.rows v.input (pw ℓ (two*a.f))) ⋏
    u.pair.coordinateSizes mixed X p.out p.left p.right v.rows v.input y (identityMat a.m) a.m
      v.size a.b a.k a.f a.level a.upperDivisor (S.normalizer*a.identityAmount) (S.normalizer*a.upperAmount)

theorem checks (h : Γ ⊢[PRAAx] a.clocks)
    (ok : Γ ⊢[PRAAx] u.tests S a ℓ mixed tag X N M z y) :
    Γ ⊢[PRAAx] u.program.checks S a ℓ mixed tag X N M z y := by
  have even := h.andE₂.andE₂.andE₂.andE₁
  have cfg := PairScan.config_at (Γ := Γ) M N (identityMat a.m) a.m z y zero
    (a.comparisonData mixed ℓ S.normalizer) u.extra
  refine .andI ok.andE₁ ?_
  cases mixed
  · let v := u.program.scan S a ℓ false tag X N M z y
    let p := v.program
    have read : Γ ⊢[PRAAx] inst1 PairScan.config v.input ≐
        sameData (pw (pw ℓ (two*a.f)) a.k) a.upperDivisor (S.normalizer*a.upperAmount) := by
      refine cfg.eqTrans ?_
      change _ ⊢[PRAAx] sameData (pw ℓ (two*(a.k*a.f))) _ _ ≐ _
      have e : Γ ⊢[PRAAx] pw ℓ (two*(a.k*a.f)) ≐ pw (pw ℓ (two*a.f)) a.k := by ipra_pow_eq
      ipra_rw [e] using [subst_sameData]
    have table : Γ ⊢[PRAAx] u.pair.sameTable v.rows v.input (pw ℓ (two*a.f)) := ok.andE₂.andE₁
    refine .andI (u.pair.same_inputs (out := p.out) (piece := p.piece) (left := p.left)
      (right := p.right) read table).andE₂ ?_
    exact u.pair.verify_coordinate_diagonal (piece := p.piece) table read even ok.andE₂.andE₂
  let v := u.program.scan S a ℓ true tag X N M z y
  let p := v.program
  have table : Γ ⊢[PRAAx] u.pair.mixedTable v.rows v.input := ok.andE₂.andE₁
  have read : Γ ⊢[PRAAx] inst1 PairScan.config v.input ≐ mixedData a.b (a.k*a.f) a.level
      (S.normalizer*a.identityAmount) (S.normalizer*a.upperAmount) a.upperDivisor := cfg
  refine .andI (u.pair.mixed_inputs (out := p.out) (piece := p.piece) (left := p.left)
    (right := p.right) read table).andE₂ ?_
  exact u.pair.verify_coordinate_mixed (piece := p.piece) table read even ok.andE₂.andE₂

#print axioms checks

end RetainedRows

end LeanProofs.IPRA.Analysis.PairedDiscriminants
