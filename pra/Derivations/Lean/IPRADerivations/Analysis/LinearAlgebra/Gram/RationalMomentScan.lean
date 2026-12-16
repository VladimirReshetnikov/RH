import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentOutputs

/-! # Recover the two estimates at every retained pair from individual terms -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace MomentParameters

variable {s : MomentParameters n} {H Z A E : PTm n}

open RationalMatrixFamilies (PairData)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMetricTraceInequalities (nonzero_of_positive_pairing)
open LeanProofs.IPRA.Foundations.FilteredTriples (count out row col data subst_count subst_data)
open RationalMatrixFamilies.PairScan

variable {c : Cut 2} {X g g' tag : PTm 2} {i k y B M v v' z w u : PTm n}

variable {mix : Bool} {p : PairRow 2} {x : PTm n}

def matchesTerm (s : MomentParameters n) (mix : Bool) (r : PairRow n) (a b : Cut n) :=
  if mix then sameGauge a b ⋏ (lt (pw s.N s.f*a.minor) a.term ⟶ neg ((s.atLevel r).rank ≐ zero))
  else sameGauge a b

theorem checked_term {a b : Cut n} {r : PairRow n}
    (fields : Γ ⊢[PRAAx] s.matchesTerm mix r a b)
    (norm : Γ ⊢[PRAAx] s.normChecks b H Z) :
    Γ ⊢[PRAAx] s.termChecks mix r a H Z := by
  cases mix
  · exact norm_of_sameGauge fields norm
  · exact .andI (norm_of_sameGauge fields.andE₁ norm) fields.andE₂

def rowMatch (s : MomentParameters n) (mix : Bool) (c : Cut 2) (r : PairRow n)
    (i k l y : PTm n) :=
  s.calibrated r ⋏
  s.matchesTerm mix r r.x.cut (c.read k (pairT i y)) ⋏
  s.matchesTerm mix r r.y.cut (c.read l (pairT i y))

theorem checks_of_scan
    (prices : Γ ⊢[PRAAx] s.prices c X g g' H M B y v v')
    (hw : Γ ⊢[PRAAx] lt w (count (filter mix tag X (if mix then g else g')) M B
      (payload H s.m z y (if mix then v else v') x))) :
    let K := filter mix tag X (if mix then g else g')
    let a := data M B (payload H s.m z y (if mix then v else v') x)
    let r := p.read w a
    let i := inst2 (out K) w a
    let k := inst2 (row K) w a
    let l := inst2 (col K) w a
    (Γ ⊢[PRAAx] s.rowMatch mix c r i k l y) →
    (Γ ⊢[PRAAx] s.termChecks mix r r.x.cut H (inst2 X k (pairT i y)) ⋏
      s.termChecks mix r r.y.cut H (inst2 X l (pairT i y))) := by
  intro K a r i k l matchRow
  have h := retained hw
  have enabled : Γ ⊢[PRAAx] neg (inst2 g i v ≐ zero) ⋎ neg (inst2 g' i v' ≐ zero) := by
    unfold i a K
    cases mix
    · exact .orI₂ h.andE₂.andE₂.andE₂.andE₁
    · exact .orI₁ h.andE₂.andE₂.andE₂.andE₁
  have atI := output_prices prices h.andE₁ enabled
  have nz := nonzero_of_positive_pairing h.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI (checked_term matchRow.andE₂.andE₁ (price_at atI h.andE₂.andE₁ nz.andE₁))
    (checked_term matchRow.andE₂.andE₂ (price_at atI h.andE₂.andE₂.andE₁ nz.andE₂))

#print axioms checks_of_scan

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
