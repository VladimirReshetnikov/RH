import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeApart

/-! Reflection swaps the half-integer Jacobi modes without changing their Gaussian or phase observations. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectMode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_neg)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TerminalVacuumJacobiIndex (mode stepIndex paired)
open TerminalVacuumJacobiSummand (sample phaseIndex phaseOrder order_positive halfIndex wave)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_reflection (p q N c d : PTm n) (a b i j : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (e : Γ ⊢[PRAAx] ZT.eq j (-i-ZT.ofNat one)) :
    Γ ⊢[PRAAx] sample p q N c d a b i ≐ sample p q N c d (-a) (-b) j := by
  have spatial : Γ ⊢[PRAAx] ZT.eq (wave N (-b) j) (-wave N b i) := by
    apply ZT.derive
    simp only [wave,halfIndex,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq e,ZT.toZ_neg,ZT.toZ_sub,ZT.toZ_ofNat]
    ipra_simps
    ring
  have w := (zabs_congr (ZT.toZ_eq spatial)).eqTrans (zabs_neg _)
  have weightRead : Γ ⊢[PRAAx] weight q (zabs (wave N b i)) (two*N) c d ≐
      weight q (zabs (wave N (-b) j)) (two*N) c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,w.eqSymm,.eqRefl _,.eqRefl c,.eqRefl d] using [subst_weight]
  have phaseRead : Γ ⊢[PRAAx] ZT.eq (phaseIndex N a b i-phaseIndex N (-a) (-b) j)
      (ZT.ofNat (phaseOrder N)*ZT.ofNat zero) := by
    apply ZT.derive
    simp only [phaseIndex,ZT.toZ_eq spatial,halfIndex,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,
      ZT.toZ_ofNat,ZT.toZ_eq e,ZT.toZ_neg]
    ipra_simps
    ring
  exact qmul_congr weightRead (phase_congr p _ _ _ _ (order_positive N hN) phaseRead)

theorem reflection_at (N j : PTm n) (b : ZT n)
    (bal : Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (ZT.ofNat zero)) (s : Bool) :
    Γ ⊢[PRAAx] ZT.eq (mode (!s) N (-b) j) (-mode s N b j-ZT.ofNat one) := by
  cases s <;> simp only [mode,stepIndex,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
  all_goals ipra_lc -ZT.toZ_eq bal

theorem reflection_off (N j : PTm n) (b : ZT n)
    (bal : Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (-ZT.ofNat one)) (s : Bool) :
    Γ ⊢[PRAAx] ZT.eq (mode (!s) N (-b) (if s then j else succ j))
      (-mode s N b (if s then succ j else j)-ZT.ofNat one) := by
  cases s <;> simp only [mode,stepIndex,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
  all_goals ipra_lc -ZT.toZ_eq bal

theorem reflection_center (N : PTm n) (b : ZT n)
    (bal : Γ ⊢[PRAAx] ZT.eq (quotient b N+quotient (-b) N) (-ZT.ofNat one)) :
    Γ ⊢[PRAAx] ZT.eq (mode true N (-b) zero) (-mode true N b zero-ZT.ofNat one) := by
  simp only [mode,stepIndex,if_true]
  ipra_lc -ZT.toZ_eq bal

#print axioms reflection_center
#print axioms sample_reflection
#print axioms reflection_at
#print axioms reflection_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectMode
