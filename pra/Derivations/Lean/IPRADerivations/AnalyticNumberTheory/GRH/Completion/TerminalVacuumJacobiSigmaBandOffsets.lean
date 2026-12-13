import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandObstruction

/-! In the middle third the central offset is at most N/3. Both neighboring offsets are at least 5N/3, with one at least 2N. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandOffsets

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalReciprocal (bounded_product bound_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder euclidean remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSummand (wave halfIndex sample phaseIndex phaseOrder order_positive)
open TerminalVacuumJacobiSigmaPeakWave (offset)
open TerminalVacuumJacobiSigmaPeakWindow (center adjacent main truncate)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open private den from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSample
open TerminalVacuumJacobiSigmaBandOrbit (band)
open private wave_centered centeredOffset from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWaveRange

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaps (N : PTm n) (b : ZT n) :=
  let c := offset true N b zero
  let x := offset false N b zero
  let y := offset true N b one
  le (num 3*c) N ⋏ le (num 5*N) (num 3*x) ⋏ le (num 5*N) (num 3*y) ⋏
    (le (two*N) x ⋎ le (two*N) y)

theorem center_bound (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hm : Γ ⊢[PRAAx] band N b) :
    Γ ⊢[PRAAx] le (num 3*offset true N b zero) N := by
  let R := two*remainder b N
  have h := wave_centered true N zero b hN
  simp only [stepIndex,if_true] at h
  have e : Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b zero)) (ZT.ofNat R-ZT.ofNat N) := by
    ipra_lc [centeredOffset,R] ZT.toZ_eq h
  refine .orE (le_total R N) ?_ ?_
  · have same : (le R N) :: Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b zero))
        (-ZT.ofNat (monus N R)) := by ipra_lc ZT.toZ_eq e.wk - natEq (eq_add_of_le Prf.hyp0)
    have read := (zabs_congr (ZT.toZ_eq same)).eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _))
    have eq := eq_add_of_le (show (le R N) :: Γ ⊢[PRAAx] le R N from Prf.hyp0)
    refine le_congr (congrMul (.eqRefl _) read).eqSymm (.eqRefl _) ?_
    ipra_le 2*sl hm.andE₁.wk using rw [natEq eq]; unfold R; ipra_simps; ring
  · have same : (le N R) :: Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b zero))
        (ZT.ofNat (monus R N)) := by ipra_lc ZT.toZ_eq e.wk + natEq (eq_add_of_le Prf.hyp0)
    have read := (zabs_congr (ZT.toZ_eq same)).eqTrans (zabs_ofNat _)
    have eq := eq_add_of_le (show (le N R) :: Γ ⊢[PRAAx] le N R from Prf.hyp0)
    have u : Γ ⊢[PRAAx] le (num 3*R) (num 4*N) := by unfold R; ipra_le 2*sl hm.andE₂
    have hh := le_congr (congrMul (.eqRefl _) eq) (.eqRefl _) u.wk
    refine le_congr (congrMul (.eqRefl _) read).eqSymm (.eqRefl _) ?_
    ipra_le sl hh

theorem bounds (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hm : Γ ⊢[PRAAx] band N b) :
    Γ ⊢[PRAAx] gaps N b := by
  let R := remainder b N
  let S := monus N R
  have x := wave_centered false N zero b hN
  have y := wave_centered true N one b hN
  simp only [stepIndex,if_true,Bool.false_eq_true,if_false] at x y
  have eq : Γ ⊢[PRAAx] N ≐ R+S := eq_add_of_le (le_of_lt (euclidean b N hN).andE₂)
  have hx : Γ ⊢[PRAAx] ZT.eq (wave N b (mode false N b zero)) (ZT.ofNat (N+two*R)) := by
    ipra_lc [centeredOffset,R] ZT.toZ_eq x
  have hy : Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b one)) (-ZT.ofNat (N+two*S)) := by
    ipra_lc [centeredOffset,R] ZT.toZ_eq y-2*natEq eq
  have u := (zabs_congr (ZT.toZ_eq hx)).eqTrans (zabs_ofNat _)
  have v := (zabs_congr (ZT.toZ_eq hy)).eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _))
  have hs := (TerminalVacuumJacobiSigmaBandOrbit.complement N R hN hm).andE₁
  refine .andI (center_bound N b hN hm) (.andI ?_ (.andI ?_ ?_))
  · exact le_congr (.eqRefl _) (congrMul (.eqRefl _) u.eqSymm) (by ipra_le 2*sl hm.andE₁)
  · exact le_congr (.eqRefl _) (congrMul (.eqRefl _) v.eqSymm) (by ipra_le 2*sl hs)
  · refine .orE (le_total N (two*R)) ?_ ?_
    · have t : le N (two*R) :: Γ ⊢[PRAAx] le N (two*R) := Prf.hyp0
      exact .orI₁ (le_congr (.eqRefl _) u.wk.eqSymm (by ipra_le sl t))
    · have t : le (two*R) N :: Γ ⊢[PRAAx] le (two*R) N := Prf.hyp0
      exact .orI₂ (le_congr (.eqRefl _) v.wk.eqSymm (by ipra_le sl t using rw [natEq eq.wk]; ipra_simps; ring))

#print axioms center_bound
#print axioms bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandOffsets
