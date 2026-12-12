import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxRounding

/-! Read the integer count by bounded search over hypotheses
about one Fourier value. The test needs only quarter-unit
accuracy, independent of the size of the torus. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianGammaFactorialValues (natural_congr)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrimeWindowTowerCharactersPointwise (distanceBit distance_bit_congr subst_distanceBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rate (K : PTm n) := binaryLength (K*num 4)

def closeTest : PTm 2 :=
  distanceBit (fstT (var 1)) (naturalPoint (sndT (var 1)*var 0)) one (num 4)

def readCount (z V K : PTm n) := Search.mu closeTest (succ K) (pairT z V)

ipra_subst rate [subst_binaryLength]
ipra_subst readCount [Search.mu]

theorem test_at (z V i : PTm n) :
    Γ ⊢[PRAAx] inst2 closeTest i (pairT z V) ≐ distanceBit z (naturalPoint (V*i)) one (num 4) := by
  simp only [inst2,closeTest,subst_distanceBit,subst_naturalPoint,subst_sndT,subst_fstT,
    PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,one,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact distance_bit_congr (fst_pair _ _) (natural_congr (congrMul (snd_pair _ _) (.eqRefl _)))
    (.eqRefl _) (.eqRefl _)

theorem read_count {z V K J : PTm n} (hv : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le J K)
    (h : Γ ⊢[PRAAx] distanceBounded z (naturalPoint (V*J)) K (unit (rate K))) :
    Γ ⊢[PRAAx] readCount z V K ≐ J := by
  have v : Γ ⊢[PRAAx] distanceBounded z (naturalPoint (V*J)) one (num 4) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive _) (by ipra_le!)
      (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_length_correct _).andE₁) h
  have hit := Search.search_found ((test_at z V J).eqTrans v) (Common.lt_succ_of_le hj)
  have e : Γ ⊢[PRAAx] distanceBounded z (naturalPoint (V*readCount z V K)) one (num 4) :=
    (test_at z V _).eqSymm.eqTrans hit.andE₂.andE₁
  exact Common.mul_cancel_eq (Common.pos_of_one_le hv) (unique_integer e v)

#print axioms read_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
