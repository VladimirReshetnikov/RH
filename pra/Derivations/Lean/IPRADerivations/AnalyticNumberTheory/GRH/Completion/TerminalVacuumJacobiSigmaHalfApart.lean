import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeIsolation

/-! Exclude all zeros in the coset −1/2 + Λ. The native
reciprocal height is explicit even for unreduced signed addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfApart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (height anchor_apart)
open GaussianNameBounds (U U_positive)
open GaussianNameReciprocal (apart)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaHalfUnit (reciprocalF reciprocal reciprocal_name half_unit)
open TerminalVacuumJacobiSigmaLatticeApart (cost transfer)
open TerminalVacuumJacobiSigmaLatticeInverse (inverse)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)
open private small from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def halfHeight (B d H : PTm n) :=
  let x := sigma B d H (halfPoint B) o
  let y := reciprocal B d H
  height sigmaF reciprocalF x y (U reciprocalF y)

theorem half_apart (B d H : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] apart sigmaF (halfHeight B d H) (sigma B d H (halfPoint B) o) := by
  have hx := sigma_name B d H (halfPoint B) o hB hd
  have hy := reciprocal_name B d H hB hd
  exact anchor_apart _ _ _ _ _ (U_positive _ _) hx hy (small _ _ hy) (half_unit _ _ _ _ hB hd)

def coset (B : PTm n) (a b u v : ZT n) :=
  ZT.eq a (ZT.ofNat B*(ZT.ofNat two*u-ZT.ofNat one)) ⋏ ZT.eq b (ZT.ofNat (two*B)*v)

def anchor (B d H : PTm n) (a b u v : ZT n) :=
  cost (sigma B d H a b) (inverse B d H (halfHeight B d H) (halfPoint B) o u v)

theorem translated (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (address : Γ ⊢[PRAAx] coset B a b u v) :
    Γ ⊢[PRAAx] apart sigmaF (anchor B d H a b u v) (sigma B d H a b) :=
  transfer B d H _ (halfPoint B) o u v a b hB hd (half_apart B d H hB hd)
    (by ipra_lc [displace,halfPoint] ZT.toZ_eq address.andE₁) (by ipra_lc [displace] ZT.toZ_eq address.andE₂)

theorem excludes (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (address : Γ ⊢[PRAAx] coset B a b u v) :
    Γ ⊢[PRAAx] neg (vanishes B d H a b) :=
  excludes_zero _ _ _ zero (sigma_name B d H a b hB hd) (translated B d H a b u v hB hd address)

#print axioms half_apart
#print axioms translated
#print axioms excludes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfApart
