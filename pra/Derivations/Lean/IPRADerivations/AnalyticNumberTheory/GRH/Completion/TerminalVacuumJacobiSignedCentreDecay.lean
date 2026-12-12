import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentreShiftRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedInterval

/-! The fixed mode address retains geometric Gaussian decay for both
directions of center change. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedCentreDecay

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_same)
open GaussianEulerDecayMesh (observation)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumJacobiCentreShift (positive_at negative_at)
open TerminalVacuumJacobiCentreShiftRate (later_decay)
open TerminalVacuumJacobiCentredModes (same_mode radial_congr)
open TerminalVacuumJacobiGaugeCoordinates (radialSquare)
open TerminalVacuumJacobiGaugeDecay (radial_decay)
open TerminalVacuumJacobiGaugeSamples (denominator)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSignedInterval (centreCases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lower_address (N j : PTm n) (b b' : ZT n)
    (pos : Γ ⊢[PRAAx] le one j)
    (down : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient b' N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] ZT.eq (mode false N b j) (mode false N b' (pred j)) := by
  have read := ZT.toZ_eq (positive_at N (pred j) b' b down)
  have eq := natEq (Common.pos_of_one_le' j pos)
  apply ZT.derive
  simp only [mode,stepIndex,Bool.false_eq_true,if_false,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat] at read ⊢
  ipra_simps
  linear_combination eq-read

private theorem neighbour_bound (back : Bool) (q N c e H j k K : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (high : Γ ⊢[PRAAx] le (num 8) k) (hk : Γ ⊢[PRAAx] le k K)
    (hj : Γ ⊢[PRAAx] le j (succ k)) (qTail : Γ ⊢[PRAAx] le (num 6*K) q) :
    Γ ⊢[PRAAx] bounded
      (observation (c*radialSquare N H b (mode back N b k)) (denominator N e) q)
      (num 3*num 64) (unit (num 6*j)) := by
  let U := unit (num 6*k)
  let V := unit (num 6*j)
  have unitBound := unit_monotone (mul_le_mul_left (num 6) hj)
  have exponent : Γ ⊢[PRAAx] num 6*succ k ≐ num 6*k+num 6 := by ipra_ring
  have units : Γ ⊢[PRAAx] unit (num 6*succ k) ≐ U*num 64 :=
    (congrAp2 powF exponent (.eqRefl two)).eqTrans
      ((pw_add two _ _).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 6)))
  have paid : Γ ⊢[PRAAx] le (num 3*V) ((num 3*num 64)*U) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 3)
      (le_congr (.eqRefl _) units unitBound))
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _) paid
    (radial_decay back q N c e H k b hN he hc high (le_trans (mul_le_mul_left (num 6) hk) qTail))

theorem down_decay (back : Bool) (q N c e H j K : PTm n) (b b' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (high : Γ ⊢[PRAAx] le (num 9) j) (hj : Γ ⊢[PRAAx] lt j K)
    (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (down : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient b' N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] bounded
      (observation (c*radialSquare N H b' (mode back N b j)) (denominator N e) q)
      (num 3*num 64) (unit (num 6*j)) := by
  have low : Γ ⊢[PRAAx] le (num 8) j := le_trans (by ipra_le!) high
  cases back
  · let k := pred j
    have pos : Γ ⊢[PRAAx] le one j := le_trans (by ipra_le!) high
    have eq : Γ ⊢[PRAAx] succ k ≐ j := (Common.pos_of_one_le' j pos).eqSymm
    have small : Γ ⊢[PRAAx] le (num 8) k := by
      have leSucc : Γ ⊢[PRAAx] le (num 9) (succ k) := le_congr (.eqRefl _) eq.eqSymm high
      ipra_le sl leSucc
    have atK : Γ ⊢[PRAAx] le k K := le_trans (le_congr (.eqRefl _) eq (le_succ_self k)) (le_of_lt hj)
    have late := neighbour_bound false q N c e H j k K b' hN he hc small atK
      (le_congr (.eqRefl _) eq.eqSymm (le_refl j)) qTail
    exact bound_congr (radial_congr q N c H _ b' _ _ (lower_address N j b b' pos down)).eqSymm
      (.eqRefl _) (.eqRefl _) late
  · have late := neighbour_bound true q N c e H j (succ j) K b' hN he hc
      (le_trans low (le_succ_self j)) hj (le_trans (le_succ_self j) (le_succ_self (succ j))) qTail
    exact bound_congr (radial_congr q N c H _ b' _ _ (negative_at N j b' b down))
      (.eqRefl _) (.eqRefl _) late

/-- One common cap applies at all fixed addresses when the two
centers differ by at most one. -/
theorem later_fixed (back : Bool) (q N c e H j K : PTm n) (b b' : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (high : Γ ⊢[PRAAx] le (num 9) j) (hj : Γ ⊢[PRAAx] lt j K)
    (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (centre : Γ ⊢[PRAAx] centreCases N b b') :
    Γ ⊢[PRAAx] bounded
      (observation (c*radialSquare N H b' (mode back N b j)) (denominator N e) q)
      (num 3*num 64) (unit (num 6*j)) := by
  have low : Γ ⊢[PRAAx] le (num 8) j := le_trans (by ipra_le!) high
  refine .orE centre ?_ ?_
  · have late := neighbour_bound (Γ := ZT.eq (quotient b N) (quotient b' N) :: Γ)
      back q N c e H j j K b' hN.wk he.wk hc.wk
      low.wk (le_of_lt hj.wk) (le_succ_self j) qTail.wk
    exact bound_congr (radial_congr q N c H _ b' _ _ (same_mode back N j b b' Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _) late
  · exact .orE Prf.hyp0
      (later_decay back q N c e H j K b b' hN.wk.wk he.wk.wk hc.wk.wk high.wk.wk hj.wk.wk qTail.wk.wk Prf.hyp0)
      (down_decay back q N c e H j K b b' hN.wk.wk he.wk.wk hc.wk.wk high.wk.wk hj.wk.wk qTail.wk.wk Prf.hyp0)

#print axioms down_decay
#print axioms later_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedCentreDecay
