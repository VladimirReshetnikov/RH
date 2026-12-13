import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfApart

/-! Closed iPRA nonvanishing certificate for the entire
real half-period coset, with the reciprocal of the actual sigma
name computed at the indicated height. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfLaw

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameReciprocal (nameF nameData apart product_one)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiSigmaHalfApart (coset anchor translated excludes)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def statement (B d H : PTm n) (a b u v : ZT n) :=
  let x := sigma B d H a b
  let k := anchor B d H a b u v
  (le one B ⋏ le (num 5) d ⋏ coset B a b u v) ⟶
    neg (vanishes B d H a b) ⋏ apart sigmaF k x ⋏
    crossEquivalent (multiplyF sigmaF (nameF sigmaF)) oneF
      (multiplyData sigmaF (nameF sigmaF) x (nameData k x)) x

theorem half_law (B d H : PTm n) (a b u v : ZT n) : Γ ⊢[PRAAx] statement B d H a b u v := by
  refine .impI ?_
  let input := le one B ⋏ le (num 5) d ⋏ coset B a b u v
  have h : input :: Γ ⊢[PRAAx] input := Prf.hyp0
  have apartness := translated B d H a b u v h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂
  exact .andI (excludes _ _ _ _ _ _ _ h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂)
    (.andI apartness (product_one _ _ _ (sigma_name _ _ _ _ _ h.andE₁ h.andE₂.andE₁) apartness))

theorem half_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4)) (decode (var 5)) (decode (var 6))) :=
  closeUniv 7 (half_law _ _ _ _ _ _ _)

#print axioms half_law
#print axioms half_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfLaw
