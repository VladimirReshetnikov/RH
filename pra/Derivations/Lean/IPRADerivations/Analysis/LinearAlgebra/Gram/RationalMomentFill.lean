import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRead

/-! # Fill both paired cuts and the four shared numerical parameters -/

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

def rowValues (k f level N x : PTm n) := pairT (pairT (pairT k f) (pairT level N)) x

def shared : PTm 2 := fstT (inst1 values (var 1))

def fill (c : Cut 2) (K : PTm 2) (p : PairRow 2) : PairRow 2 :=
  {p with
    x := {p.x with cut := fillCut c K (row K) p.x.cut}
    y := {p.y with cut := fillCut c K (col K) p.y.cut}
    k := fstT (fstT shared)
    f := sndT (fstT shared)
    M := fstT (sndT shared)
    N := sndT (sndT shared)}

theorem shared_at (w M B H m z y v cfg k f level N x : PTm n) :
    let a := parameters M B H m z y v cfg (rowValues k f level N x)
    Γ ⊢[PRAAx] inst2 shared w a ≐ pairT (pairT k f) (pairT level N) := by
  intro a
  change Γ ⊢[PRAAx] Syn.subst ![w,a] shared ≐ _
  simp only [shared,subst_fstT,subst_inst1,Syn.subst_var,Matrix.cons_val_one]
  unfold a
  ipra_rw [values_at] using [subst_inst1]
  exact fst_pair _ _

theorem calibrated_fill (s : MomentParameters n) (c : Cut 2) (K : PTm 2) (p : PairRow 2)
    (w M B H z y v cfg x : PTm n) :
    let a := parameters M B H s.m z y v cfg (rowValues s.k s.f s.level s.N x)
    Γ ⊢[PRAAx] s.calibrated ((fill c K p).read w a) := by
  intro a
  have h := shared_at (Γ := Γ) w M B H s.m z y v cfg s.k s.f s.level s.N x
  have l := (congrFst h).eqTrans (fst_pair _ _)
  have r := (congrSnd h).eqTrans (snd_pair _ _)
  simp only [calibrated,PairRow.read,fill,inst2,subst_fstT,subst_sndT]
  exact .andI ((congrFst l).eqTrans (fst_pair _ _)) (.andI ((congrSnd l).eqTrans (snd_pair _ _))
    (.andI ((congrFst r).eqTrans (fst_pair _ _)) ((congrSnd r).eqTrans (snd_pair _ _))))

#print axioms calibrated_fill

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
