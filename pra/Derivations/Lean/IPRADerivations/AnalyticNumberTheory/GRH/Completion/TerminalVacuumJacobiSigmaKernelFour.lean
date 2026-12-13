import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityWeightedIdentity

/-! The complete four-point Plücker law for the normalized sigma kernel on every signed CM grid, with no restrictions on coincidences or zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelFour

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiSigmaParityFixed (fixedF fixed fixed_name)
open TerminalVacuumJacobiSigmaParityBalance (balance relation)
open TerminalVacuumJacobiSigmaParityKernelFactor (factorF factor factor_name restoredF restored kernel_factor)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem balance_law (B d H : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let P := kernel B d H
    Γ ⊢[PRAAx] balance kernelF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s) := by
  intro P
  have p (x y z i : ZT n) := fixed_name B d x y z i hB hd
  have wgt (x y : ZT n) := factor_name B d H x y hB hd
  have law := TerminalVacuumJacobiSigmaParityWeightedIdentity.weight fixedF factorF
    _ _ _ _ _ _ _ _ _ _
    (p a b r s) (p t u v w) (p r s v w)
    (p t u a b) (p a b v w) (p t u r s)
    (wgt a b) (wgt r s) (wgt t u) (wgt v w)
    (TerminalVacuumJacobiSigmaParityFour.exact_balance B d a b r s t u v w hB hd)
  have q (x y z i : ZT n) := kernel_factor B d H x y z i hB hd
  exact TerminalVacuumJacobiSigmaParityWeightedIdentity.transport restoredF kernelF
    _ _ _ _ _ _ _ _ _ _ _ _ (q a b r s) (q t u v w) (q r s v w)
    (q t u a b) (q a b v w) (q t u r s) law

def plucker (B d H : PTm n) (a b r s t u v w : ZT n) :=
  let P := kernel B d H
  relation kernelF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s)

theorem identity (B d H : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] plucker B d H a b r s t u v w := by
  have p (x y z i : ZT n) := kernel_name B d H x y z i hB hd
  exact TerminalVacuumJacobiSigmaParityBalance.reverse _ _ _ _ _ _ _
    (p a b r s) (p t u v w) (p r s v w)
    (p t u a b) (p a b v w) (p t u r s)
    (balance_law B d H a b r s t u v w hB hd)

theorem result (B d H : PTm n) (a b r s t u v w : ZT n) :
    Γ ⊢[PRAAx] (le one B ⋏ le (num 5) d) ⟶ plucker B d H a b r s t u v w :=
  .impI (identity B d H a b r s t u v w Prf.hyp0.andE₁ Prf.hyp0.andE₂)

theorem plucker_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 19
    ((le one (var 0) ⋏ le (num 5) (var 1)) ⟶
      plucker (var 0) (var 1) (var 2)
        ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩
        ⟨var 11,var 12⟩ ⟨var 13,var 14⟩ ⟨var 15,var 16⟩ ⟨var 17,var 18⟩) :=
  closeUniv 19 (result _ _ _ _ _ _ _ _ _ _ _)

#print axioms balance_law
#print axioms identity
#print axioms result
#print axioms plucker_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelFour
