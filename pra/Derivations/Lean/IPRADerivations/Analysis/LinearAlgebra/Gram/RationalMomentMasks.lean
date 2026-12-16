import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentScan

/-! # Reuse the individual term bounds for the mixed and diagonal masks -/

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

def scanMatches (s : MomentParameters n) (mix : Bool) (c : Cut 2) (p : PairRow 2)
    (K : PTm 2) (J a y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let read := fun e => inst2 e (var 0) (Syn.shift a)
    s.shift.rowMatch mix c (p.read (var 0) (Syn.shift a)) (read (out K)) (read (row K))
      (read (col K)) (Syn.shift y))

theorem table_of_matches
    (ok : Γ ⊢[PRAAx] s.prices c X g g' H M B y v v') :
    let K := filter mix tag X (if mix then g else g')
    let d := payload H s.m z y (if mix then v else v') x
    let J := count K M B d
    let a := data M B d
    (Γ ⊢[PRAAx] s.scanMatches mix c p K J a y) →
    (Γ ⊢[PRAAx] s.tableChecks mix p X (out K) (row K) (col K) H J a y) := by
  intro K d J a rows
  unfold tableChecks PairRow.onPair
  refine .allI (.impI ?_)
  have read := rows.allOpen.wk.impE Prf.hyp0
  have prices := (shift_prices ok).wk (ψ := lt (var 0) (Syn.shift J))
  simp only [J,d,a,Syn.shift,subst_count,subst_data,subst_payload,apply_ite (Syn.subst _)] at read prices ⊢
  have tests := checks_of_scan (p := p) (mix := mix) (tag := tag) (z := Syn.shift z)
    (x := Syn.shift x) prices Prf.hyp0 read
  have cal := read.andE₁
  exact .andI cal.andE₁ (.andI cal.andE₂.andE₁
    (.andI cal.andE₂.andE₂.andE₁ (.andI cal.andE₂.andE₂.andE₂ tests)))

#print axioms table_of_matches

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
