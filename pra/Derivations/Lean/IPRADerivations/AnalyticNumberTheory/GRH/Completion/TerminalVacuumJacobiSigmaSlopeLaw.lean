import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeCovariance

/-! A closed iPRA derivation of the simple lattice zeros and
the actual signed slopes of normalized sigma. Include transport
of the derivative to every other lattice point. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeLaw

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianSection (factorData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (data)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes lattice_zero)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier)
open TerminalVacuumJacobiSigmaPeriodSign (signBit)
open TerminalVacuumJacobiSigmaSlopeCovariance (weighted translate)
open TerminalVacuumJacobiSigmaSlopeDerivative (derivative lattice_derivative)
open TerminalVacuumJacobiSigmaSlopeMultiplier (at_zero)
open TerminalVacuumJacobiSigmaSlopeValue (valueF value dualF dual value_name dual_name value_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def simple (B d H u v : PTm n) :=
  let a := decode u
  let b := decode v
  let D := value d a b
  let I := dual d a b
  vanishes B d H (displace (two*B) o a) (displace (two*B) o b) ⋏
  derivative d H u v ⋏ pointCN valueF D ⋏ pointCN dualF I ⋏
  crossEquivalent (multiplyF valueF dualF) oneF (multiplyData valueF dualF D I) zero ⋏
  crossEquivalent (multiplyF tF valueF) phaseF (multiplyData tF valueF (factorData one d a b) D)
    (data two (ZT.ofNat (signBit a b)))

def statement (B d H u v x y : PTm n) :=
  let N := two*B
  let a := decode u
  let b := decode v
  let D := value d a b
  let M := multiplier N d (displace N o a) (displace N o b) (decode x) (decode y)
  (le one B ⋏ le (num 5) d ⋏ le one H) ⟶ simple B d H u v ⋏
    crossEquivalent valueF multiplierF D (multiplier N d o o a b) ⋏
    crossEquivalent (multiplyF valueF multiplierF) valueF (multiplyData valueF multiplierF D M)
      (value d (a+decode x) (b+decode y))

theorem simple_lattice_zero (B d H u v : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] simple B d H u v := by
  refine .andI (lattice_zero B d H _ _ (decode u) (decode v) hB hd ?_ ?_) ?_
  · ipra_lc [displace]
  · ipra_lc [displace]
  exact .andI (lattice_derivative _ _ _ _ hd hH) (.andI (value_name _ _ _ hd)
    (.andI (dual_name _ _ _ hd) (.andI (value_unit _ _ _ hd) (weighted _ _ _ hd))))

theorem slope_law (B d H u v x y : PTm n) : Γ ⊢[PRAAx] statement B d H u v x y := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d ⋏ le one H) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d ⋏ le one H := Prf.hyp0
  have hN := Common.one_le_mul _ _ Common.one_le_two h.andE₁
  have hd := h.andE₂.andE₁
  exact .andI (simple_lattice_zero B d H u v h.andE₁ hd h.andE₂.andE₂)
    (.andI (at_zero _ _ _ _ hN hd) (translate _ _ _ _ _ _ hN hd))

theorem slope_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (statement (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) :=
  closeUniv 7 (slope_law _ _ _ _ _ _ _)

#print axioms simple_lattice_zero
#print axioms slope_law
#print axioms slope_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeLaw
