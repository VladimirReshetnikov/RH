import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanConfig
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentMasks

/-! # Read each side of a pair directly from the term's cut program -/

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

variable {K : PTm 2}

def readField (K side field : PTm 2) : PTm 2 :=
  let a := sndT (sndT (var 1))
  let y := sndT (fstT (sndT a))
  inst2 field side (pairT (out K) y)

def fillCut (c : Cut 2) (K side : PTm 2) (x : Cut 2) : Cut 2 :=
  {x with
    rank := readField K side c.rank, term := readField K side c.term,
    minor := readField K side c.minor, index := readField K side c.index}

theorem readField_at (K side field : PTm 2) (w M B H m z y v x : PTm n) :
    let a := data M B (payload H m z y v x)
    Γ ⊢[PRAAx] inst2 (readField K side field) w a ≐
      inst2 field (inst2 side w a) (pairT (inst2 (out K) w a) y) := by
  intro a
  unfold a inst2
  simp only [readField,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  refine congrInst2 field (.eqRefl _) (Common.congrPairT (.eqRefl _) ?_)
  unfold data payload
  ipra_rw [snd_pair _ _,snd_pair _ _,snd_pair _ _,fst_pair _ _,snd_pair _ _]

theorem fillCut_at (c : Cut 2) (K side : PTm 2) (p : Cut 2) (w M B H m z y v x : PTm n) :
    let a := data M B (payload H m z y v x)
    Γ ⊢[PRAAx] sameGauge ((fillCut c K side p).read w a)
      (c.read (inst2 side w a) (pairT (inst2 (out K) w a) y)) := by
  intro a
  have h := fun field => readField_at (Γ := Γ) K side field w M B H m z y v x
  exact .andI (h c.rank) (.andI (h c.term) (.andI (h c.minor) (h c.index)))

#print axioms fillCut_at

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants
