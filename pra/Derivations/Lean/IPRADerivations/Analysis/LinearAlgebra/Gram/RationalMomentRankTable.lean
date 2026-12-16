import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentSelection

/-! # The rank condition of a generated mixed row follows from its entry -/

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

private theorem rank_guard_row {r : PairRow n}
    (cal : Γ ⊢[PRAAx] s.calibrated r)
    (ok : Γ ⊢[PRAAx] r.rankedEntry) :
    let check := fun d : Cut n =>
      lt (pw s.N s.f*d.minor) d.term ⟶ neg ((s.atLevel r).rank ≐ zero)
    Γ ⊢[PRAAx] check r.x.cut ⋏ check r.y.cut := by
  intro check
  have h := ok.andE₂
  unfold calibrated at cal
  ipra_rcases cal as ⟨_,hf,_,hn⟩
  unfold PairRow.rank PairRow.index at h
  ipra_rw* [hf,hn] at h
  refine .andI ?_ ?_
  · ipra_enter [big,z] with [h]
    exact le_lt_absurd _ (h.impE z).andE₁ big
  · ipra_enter [big,z] with [h]
    exact le_lt_absurd _ (h.impE z).andE₂ big

theorem rank_guard (s : MomentParameters n) (c : Cut 2) (K : PTm 2) (p : PairRow 2)
    (J M B H z y v cfg x : PTm n) :
    let a := parameters M B H s.m z y v cfg (rowValues s.k s.f s.level s.N x)
    (Γ ⊢[PRAAx] (fill c K p).rankedTable J a) →
    (Γ ⊢[PRAAx] s.rankGuard (fill c K p) J a) := by
  intro a rows
  refine .allI (.impI ?_)
  have data := (scan_diagonal (Γ := Γ) s c K p J M B H z y v cfg x).allOpen.wk.impE Prf.hyp0
  exact rank_guard_row data.andE₁ (rows.allOpen.wk.impE Prf.hyp0)

#print axioms rank_guard

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
