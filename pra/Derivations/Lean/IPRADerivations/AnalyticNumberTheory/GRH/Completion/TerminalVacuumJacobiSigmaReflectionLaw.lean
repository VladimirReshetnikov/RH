import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaOdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeLaw

/-! The signed reflection law for sigma, its multipliers, and its
lattice derivatives with their reciprocal names. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectionLaw

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (modulus)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaOdd (sigma_odd)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier)
open TerminalVacuumJacobiSigmaPeriodSign (signBit)
open TerminalVacuumJacobiSigmaReflectMultiplier (sign_even factor_even multiplier_even)
open TerminalVacuumJacobiSigmaSlopeValue (valueF value dualF dual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slope_even (d : PTm n) (u v : ZT n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent valueF valueF (value d (-u) (-v)) (value d u v) := by
  have bit := sign_even (Γ := Γ) u v
  have sign := modulus two (ZT.ofNat (signBit (-u) (-v))) (ZT.ofNat (signBit u v))
    (ZT.ofNat zero) (Common.one_le_two (Γ := Γ)) (by ipra_lc natEq bit)
  have radial := TerminalVacuumJacobiSigmaReflectRadial.even one d u v (le_refl _) hd
  ipra_name_ring with [sign,radial] using [valueF,value,phaseF]

theorem dual_even (d : PTm n) (u v : ZT n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent dualF dualF (dual d (-u) (-v)) (dual d u v) := by
  have bit := sign_even (Γ := Γ) u v
  have sign := modulus two (-ZT.ofNat (signBit (-u) (-v))) (-ZT.ofNat (signBit u v))
    (ZT.ofNat zero) (Common.one_le_two (Γ := Γ)) (by ipra_lc -natEq bit)
  ipra_name_ring with [sign,factor_even one d u v (le_refl _) hd] using [dualF,dual,phaseF]

def statement (B d H x y r s : PTm n) :=
  let a := decode x
  let b := decode y
  let u := decode r
  let v := decode s
  let N := two*B
  (le one B ⋏ le (num 5) d) ⟶
    crossEquivalent sigmaF (negativeF sigmaF) (sigma B d H (-a) (-b)) (negativeData (sigma B d H a b)) ⋏
    crossEquivalent multiplierF multiplierF (multiplier N d (-a) (-b) (-u) (-v)) (multiplier N d a b u v) ⋏
    signBit (-u) (-v) ≐ signBit u v ⋏
    crossEquivalent valueF valueF (value d (-u) (-v)) (value d u v) ⋏
    crossEquivalent dualF dualF (dual d (-u) (-v)) (dual d u v)

theorem reflection_law (B d H x y r s : PTm n) : Γ ⊢[PRAAx] statement B d H x y r s := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  have hN := Common.one_le_mul _ _ Common.one_le_two h.andE₁
  exact .andI (sigma_odd B d H _ _ h.andE₁ h.andE₂)
    (.andI (multiplier_even _ _ _ _ _ _ hN h.andE₂)
      (.andI (sign_even _ _) (.andI (slope_even _ _ _ h.andE₂) (dual_even _ _ _ h.andE₂))))

theorem reflection_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (statement (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) :=
  closeUniv 7 (reflection_law _ _ _ _ _ _ _)

#print axioms slope_even
#print axioms dual_even
#print axioms reflection_law
#print axioms reflection_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectionLaw
