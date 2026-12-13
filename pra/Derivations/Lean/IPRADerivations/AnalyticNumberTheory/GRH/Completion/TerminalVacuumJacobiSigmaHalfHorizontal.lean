import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfVertical

/-! A reciprocal on every translate of the real half-period, with no choice of a reduced signed representative. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfHorizontal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameReciprocal (apart)
open GaussianBoundedInverseApartness (anchor_apart)
open GaussianNameBounds (U U_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder euclidean quotient)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaHalfUnit (reciprocalF reciprocal reciprocal_name half_unit)
open TerminalVacuumJacobiSigmaHalfWave (midway)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaLatticeInverse (inverse)
open private small from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def base (B d H : PTm n) :=
  let y := reciprocal B d H
  GaussianBoundedInverseApartness.height sigmaF reciprocalF
    (sigma B d H (halfPoint B) o) y (U reciprocalF y)

theorem fixed (B d H : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] apart sigmaF (base B d H) (sigma B d H (halfPoint B) o) := by
  have hy := reciprocal_name B d H hB hd
  exact anchor_apart _ _ _ _ _ (U_positive _ _) (sigma_name B d H (halfPoint B) o hB hd)
    hy (small _ _ hy) (half_unit B d H _ hB hd)

def height (B d H : PTm n) (a b : ZT n) :=
  TerminalVacuumJacobiSigmaLatticeApart.cost (sigma B d H a b)
    (inverse B d H (base B d H) (halfPoint B) o (quotient a (two*B)+ZT.ofNat one) (quotient b (two*B)))

theorem horizontal (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hm : Γ ⊢[PRAAx] midway (two*B) a) (hz : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero) :
    Γ ⊢[PRAAx] apart sigmaF (height B d H a b) (sigma B d H a b) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have f := (euclidean a (two*B) hN).andE₁
  have g := (euclidean b (two*B) hN).andE₁
  have r := Common.two_mul_cancel hm
  exact TerminalVacuumJacobiSigmaLatticeApart.transfer B d H _ (halfPoint B) o
    (quotient a (two*B)+ZT.ofNat one) (quotient b (two*B)) a b hB hd (fixed B d H hB hd)
    (by ipra_lc [displace,halfPoint] ZT.toZ_eq f+natEq r)
    (by ipra_lc [displace] ZT.toZ_eq g+natEq hz)

#print axioms fixed
#print axioms horizontal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfHorizontal
