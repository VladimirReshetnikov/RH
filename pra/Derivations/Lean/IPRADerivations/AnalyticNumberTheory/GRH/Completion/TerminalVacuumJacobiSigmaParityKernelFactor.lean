import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCandidate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaScalarComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelMinor

/-! Factor the normalized sigma kernel into its two independent point weights and the gauged Jacobi pair. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityKernelFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (multiply_associative multiply_commutative)
open TerminalVacuumJacobiSigmaParityFixed (fixedF fixed fixed_name at_name)
open TerminalVacuumJacobiSigmaParityRotation (phase_name)
open TerminalVacuumJacobiSigmaParityExchange (exchange)
open TerminalVacuumJacobiSigmaName (candidateF candidateData candidate_name twistedF twistedData twisted_name)
open TerminalVacuumJacobiSigmaPeriodFactor (inverse_name)
open TerminalVacuumJacobiSigmaPolarInverse (dualF dualData inverses)
local notation "PF" => TerminalVacuumJacobiSigmaParityBalance.prodF
local notation "mulName" => TerminalVacuumJacobiSigmaParityBalance.prod
open TerminalVacuumJacobiSigmaParityCandidate (weight weight_name candidate_pair)
open TerminalVacuumJacobiSigmaNormalize (scalarF scalar)
open TerminalVacuumJacobiSigmaScalarComparison (scalar_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorF := multiplyF scalarF dualF
def factor (B d H : PTm n) (a b : ZT n) :=
  multiplyData scalarF dualF (scalar d H) (weight B d a b)
def restoredF := multiplyF (PF factorF) fixedF
def restored (B d H : PTm n) (a b r s : ZT n) :=
  multiplyData (PF factorF) fixedF
    (mulName factorF (factor B d H a b) (factor B d H r s)) (fixed B d a b r s)

theorem factor_name (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN factorF (factor B d H a b) :=
  multiply_fast _ _ _ _ (scalar_name d H hd) (weight_name B d a b hB hd)

theorem kernel_factor (B d H : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent restoredF kernelF (restored B d H a b r s) (kernel B d H a b r s) := by
  have z := scalar_name d H hd
  have x := weight_name B d a b hB hd
  have y := weight_name B d r s hB hd
  have t := fixed_name B d a b r s hB hd
  have u := multiply_fast _ _ _ _ z z
  have v := multiply_fast _ _ _ _ x y
  have e := cross_symm _ _ _ _ (TerminalVacuumJacobiSigmaParityExchange.exchange _ _ _ _ _ _ z z x y)
  have start := NameTactics.multiply_cross e t
  have associate := multiply_associative _ _ _ _ _ _ u v t
  have combine := NameTactics.multiply_cross u (candidate_pair B d a b r s hB hd)
  have last := TerminalVacuumJacobiSigmaParityExchange.exchange _ _ _ _ _ _ z z
    (candidate_name B d (a+r) (b+s) hB hd) (candidate_name B d (a-r) (b-s) hB hd)
  exact cross_trans _ _ _ _ _ _ start (cross_trans _ _ _ _ _ _ associate
    (cross_trans _ _ _ _ _ _ combine last))

#print axioms factor_name
#print axioms kernel_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityKernelFactor
