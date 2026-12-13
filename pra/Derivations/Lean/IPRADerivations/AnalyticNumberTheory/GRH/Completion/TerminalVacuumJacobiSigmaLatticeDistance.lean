import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeZero

/-! Measure displacement from a lattice point in the signed
coordinates used by the derivative modulus. Distance zero means
both rational coordinates agree exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeDistance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSignedGeometry (realCoordinate size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offset (B : PTm n) (a u : ZT n) := a-ZT.ofNat (two*B)*u

def distance (B : PTm n) (a b u v : ZT n) := size (offset B a u) (offset B b v)

def atPoint (B : PTm n) (a b u v : ZT n) :=
  ZT.eq a (ZT.ofNat (two*B)*u) ⋏ ZT.eq b (ZT.ofNat (two*B)*v)

theorem restore (B : PTm n) (a u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq a (displace (two*B) (offset B a u) u) := by
  ipra_lc [displace,offset]

private theorem components (a : ZT n) (h : Γ ⊢[PRAAx] zabs a ≐ zero) :
    Γ ⊢[PRAAx] a.pos ≐ a.neg := by
  change Γ ⊢[PRAAx] monus a.pos a.neg + monus a.neg a.pos ≐ zero at h
  have left : Γ ⊢[PRAAx] le a.pos a.neg := Common.add_eq_zero_left h
  have right : Γ ⊢[PRAAx] le a.neg a.pos := Common.add_eq_zero_right h
  exact le_antisymm left right

theorem size_zero (a b : ZT n) (h : Γ ⊢[PRAAx] size a b ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat zero) ⋏ ZT.eq b (ZT.ofNat zero) := by
  unfold size at h
  have line := components (realCoordinate a b) (Common.add_eq_zero_left h)
  have vertical := components b (Common.add_eq_zero_right h)
  have re : Γ ⊢[PRAAx] ZT.eq (realCoordinate a b) (ZT.ofNat zero) :=
    (add_zero _).eqTrans (line.eqTrans (zero_add _).eqSymm)
  have im : Γ ⊢[PRAAx] ZT.eq b (ZT.ofNat zero) :=
    (add_zero _).eqTrans (vertical.eqTrans (zero_add _).eqSymm)
  have twice : Γ ⊢[PRAAx] two*(a.pos+zero) ≐ two*(zero+a.neg) := by
    have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat two*a) (ZT.ofNat zero) := by
      ipra_lc [realCoordinate] ZT.toZ_eq re-ZT.toZ_eq im
    change Γ ⊢[PRAAx] (two*a.pos+zero*a.neg)+zero ≐ zero+(two*a.neg+zero*a.pos) at e
    ipra_lc natEq e
  exact .andI (Common.two_mul_cancel twice) im

theorem at_point (B : PTm n) (a b u v : ZT n) (h : Γ ⊢[PRAAx] distance B a b u v ≐ zero) :
    Γ ⊢[PRAAx] atPoint B a b u v := by
  have e := size_zero (offset B a u) (offset B b v) h
  exact .andI (by ipra_lc [offset] ZT.toZ_eq e.andE₁) (by ipra_lc [offset] ZT.toZ_eq e.andE₂)

#print axioms restore
#print axioms size_zero
#print axioms at_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaLatticeDistance
