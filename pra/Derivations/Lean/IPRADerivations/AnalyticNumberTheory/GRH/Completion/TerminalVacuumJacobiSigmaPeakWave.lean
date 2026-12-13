import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelBaseLaw

/-! Precisely locate the dominant mode in every vertical strip.
The nearest frequency has doubled offset at most N. Beyond the two
adjacent frequencies the absolute offsets grow by 2N per step. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakWave

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder euclidean)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSummand (wave halfIndex)
open TerminalVacuumJacobiOrigin (odd)
open private wave_centered centeredOffset from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWaveRange

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offset (back : Bool) (N : PTm n) (b : ZT n) (j : PTm n) :=
  zabs (wave N b (mode back N b j))

theorem central (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (offset true N b zero) N := by
  let R := two*remainder b N
  have bound : Γ ⊢[PRAAx] le R (two*N) := mul_le_mul_left _ (le_of_lt (euclidean b N hN).andE₂)
  have e : Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b zero)) (ZT.ofNat R-ZT.ofNat N) := by
    have h := wave_centered true N zero b hN
    simp only [stepIndex,if_true] at h
    ipra_lc [centeredOffset,R] ZT.toZ_eq h
  refine .orE (le_total R N) ?_ ?_
  · have same : (le R N) :: Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b zero))
        (-ZT.ofNat (monus N R)) := by ipra_lc ZT.toZ_eq e.wk - natEq (eq_add_of_le Prf.hyp0)
    have read := (zabs_congr (ZT.toZ_eq same)).eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _))
    exact le_congr read.eqSymm (.eqRefl _) (le_congr (.eqRefl _) (eq_add_of_le Prf.hyp0).eqSymm (le_add_left _ _))
  · have same : (le N R) :: Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b zero))
        (ZT.ofNat (monus R N)) := by ipra_lc ZT.toZ_eq e.wk + natEq (eq_add_of_le Prf.hyp0)
    have read := (zabs_congr (ZT.toZ_eq same)).eqTrans (zabs_ofNat _)
    refine le_congr read.eqSymm (.eqRefl _) ?_
    have h := le_congr (eq_add_of_le (show (le N R) :: Γ ⊢[PRAAx] le N R from Prf.hyp0)) (.eqRefl _) bound.wk
    ipra_le sl h

theorem positive (N j : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (N*odd j) (offset false N b j) := by
  have h := wave_centered false N j b hN
  simp only [stepIndex,Bool.false_eq_true,if_false] at h
  have e : Γ ⊢[PRAAx] ZT.eq (wave N b (mode false N b j)) (ZT.ofNat (N*odd j+two*remainder b N)) := by
    ipra_lc [odd,centeredOffset] ZT.toZ_eq h
  exact le_congr (.eqRefl _) ((zabs_congr (ZT.toZ_eq e)).eqTrans (zabs_ofNat _)).eqSymm (le_add_right _ _)

theorem negative (N j : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (N*odd j) (offset true N b (succ j)) := by
  have h := wave_centered true N (succ j) b hN
  simp only [stepIndex,if_true] at h
  have e : Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b (succ j)))
      (-ZT.ofNat (N*odd j+two*monus N (remainder b N))) := by
    ipra_lc [odd,centeredOffset] ZT.toZ_eq h - 2*natEq (eq_add_of_le (le_of_lt (euclidean b N hN).andE₂))
  exact le_congr (.eqRefl _) ((zabs_congr (ZT.toZ_eq e)).eqTrans
    ((zabs_neg _).eqTrans (zabs_ofNat _))).eqSymm (le_add_right _ _)

#print axioms central
#print axioms positive
#print axioms negative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakWave
