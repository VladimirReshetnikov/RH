import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityNative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTranspose

/-! Both parities at a single dyadic precision with arbitrary later radial, angular and coefficient clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCommon

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameBounds (U sample_bound)
open GaussianNameArithmetic (multiplyModulus multiplyData multiply_fast product_distance addData add_fast sum_distance)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiSummand (sample)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityWaves (modeF pairF mode_name)
open TerminalVacuumJacobiSigmaParityRadial (cap)
open TerminalVacuumJacobiSigmaParityRaw (raw cost)
open TerminalVacuumJacobiSigmaParityBlock (blockF)
open TerminalVacuumJacobiSigmaParityNative (nativePair loss pair_name pair_error)
open TerminalVacuumJacobiSigmaParityProgram (parameters)
open TerminalVacuumJacobiSigmaParityTranspose (rawBody raw_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def original (N d : PTm n) (a b r s x y : ZT n) :=
  addData (nativePair N d a b r s (x+y) (column false x y))
    (nativePair N d a b r s (y+x) (column true y x))

def errorCost (N d : PTm n) (a b r s x y : ZT n) :=
  GaussianNameRingLaws.three+(loss N d a b r s (x+y) (column false x y)+
    loss N d a b r s (y+x) (column true y x))

theorem original_name (N d : PTm n) (a b r s x y : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN blockF (original N d a b r s x y) :=
  add_fast _ _ _ _ (pair_name _ _ _ _ _ _ _ _ hN hd) (pair_name _ _ _ _ _ _ _ _ hN hd)

theorem cell_error (N d p q k j L H t u : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p)
    (hq : Γ ⊢[PRAAx] le j q) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (ap2 blockF j (original N d a b r s ⟨t,L⟩ ⟨u,L⟩))
      (inst2 rawBody u (pairT t (parameters p q N (numerator d k) (denominator k) L H a b r s)))
      (errorCost N d a b r s ⟨t,L⟩ ⟨u,L⟩) (unit j) := by
  let x : ZT n := ⟨t,L⟩
  let y : ZT n := ⟨u,L⟩
  have z := pair_name N d a b r s (x+y) (column false x y) hN hd
  have w := pair_name N d a b r s (y+x) (column true y x) hN hd
  have hU := unit_positive (Γ := Γ) j
  have cmp := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU
    (pair_error N d p q k j a b r s (x+y) (column false x y) hN hd hp hq hk)
    (pair_error N d p q k j a b r s (y+x) (column true y x) hN hd hp hq hk)
  have err := distance_triangle_same _ _ _ _ _ _ hU (add_sample_error _ _ _ _ j z w) cmp
  exact distance_congr (.eqRefl _) (raw_at p q N _ _ L H t u a b r s).eqSymm (.eqRefl _) (.eqRefl _) err

#print axioms original_name
#print axioms cell_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCommon
