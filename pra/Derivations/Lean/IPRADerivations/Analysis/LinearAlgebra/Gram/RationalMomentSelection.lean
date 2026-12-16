import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentFill

/-! # Obtain the two table comparisons from the generated row programs -/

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

variable {J cfg x : PTm n}

def rankGuard (s : MomentParameters n) (p : PairRow 2) (J a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := p.read (var 0) (Syn.shift a)
    let check := fun d : Cut (n+1) =>
      lt (pw s.shift.N s.shift.f*d.minor) d.term ⟶ neg ((s.shift.atLevel r).rank ≐ zero)
    check r.x.cut ⋏ check r.y.cut)

theorem scan_diagonal (s : MomentParameters n) (c : Cut 2) (K : PTm 2) (p : PairRow 2)
    (J M B H z y v cfg x : PTm n) :
    let a := parameters M B H s.m z y v cfg (rowValues s.k s.f s.level s.N x)
    Γ ⊢[PRAAx] s.scanMatches false c (fill c K p) K J a y := by
  intro a
  refine .allI (.impI ?_)
  let V := rowValues s.shift.k s.shift.f s.shift.level s.shift.N (Syn.shift x)
  have side := fun side cut => fillCut_at
    (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) c K side cut (var 0) (Syn.shift M)
      (Syn.shift B) (Syn.shift H) s.shift.m (Syn.shift z) (Syn.shift y) (Syn.shift v)
      (pairT (Syn.shift cfg) V)
  simp only [a,Syn.shift,subst_parameters,rowValues,subst_pairT,level,PTm.subst_mul]
  exact .andI (calibrated_fill s.shift c K p _ _ _ _ _ _ _ _ _)
    (.andI (side (row K) p.x.cut) (side (col K) p.y.cut))

theorem scan_mixed (s : MomentParameters n) (c : Cut 2) (K : PTm 2) (p : PairRow 2)
    (J M B H z y v cfg x : PTm n) :
    let a := parameters M B H s.m z y v cfg (rowValues s.k s.f s.level s.N x)
    (Γ ⊢[PRAAx] s.rankGuard (fill c K p) J a) →
    (Γ ⊢[PRAAx] s.scanMatches true c (fill c K p) K J a y) := by
  intro a h
  refine .allI (.impI ?_)
  have data := (scan_diagonal (Γ := Γ) s c K p J M B H z y v cfg x).allOpen.wk.impE Prf.hyp0
  have guards := h.allOpen.wk.impE Prf.hyp0
  exact .andI data.andE₁ (.andI (.andI data.andE₂.andE₁ guards.andE₁)
    (.andI data.andE₂.andE₂ guards.andE₂))

#print axioms scan_diagonal
#print axioms scan_mixed

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
