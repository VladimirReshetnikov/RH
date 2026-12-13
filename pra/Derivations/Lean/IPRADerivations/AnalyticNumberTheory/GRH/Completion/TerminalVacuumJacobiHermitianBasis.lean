import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCanonicalPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeCoordinates

/-! Exact signed numerators in the principal CM basis. With
β = (1+i√d)/2 and z = (a+βb)/N, normNumerator is 4N²|z|².
The real and imaginary pair numerators also retain the orientation
of the original lattice multiplier. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHermitianBasis

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq subst_zabs)
open TerminalVacuumFourierPeriodRows (basisConstant basis_constant)
open TerminalVacuumJacobiGaugeCoordinates (phaseCorrection)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumPeriodPhase (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def realCoordinate (a b : ZT n) := ZT.ofNat two*a+b
def normNumerator (d : PTm n) (a b : ZT n) :=
  let x := zabs (realCoordinate a b)
  let y := zabs b
  x*x+d*(y*y)

def exponentDenominator (d N : PTm n) := (two*d)*(N*N)
def realPair (d : PTm n) (a b u v : ZT n) :=
  realCoordinate u v*realCoordinate a b+ZT.ofNat d*(v*b)
def imagPair (a b u v : ZT n) := realCoordinate u v*b-v*realCoordinate a b
def squareReal (d : PTm n) (a b : ZT n) :=
  realCoordinate a b*realCoordinate a b-ZT.ofNat d*(b*b)
def squareImag (a b : ZT n) := realCoordinate a b*b

ipra_subst realCoordinate [ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat]
@[simp] theorem subst_normNumerator {m : ℕ} (σ : Fin n → PTm m) (d : PTm n) (a b : ZT n) :
    Syn.subst σ (normNumerator d a b) = normNumerator (Syn.subst σ d) (a.subst σ) (b.subst σ) := by
  unfold normNumerator
  rw [PTm.subst_add,PTm.subst_mul,PTm.subst_mul,PTm.subst_mul,
    subst_zabs,subst_zabs,subst_realCoordinate]
ipra_subst exponentDenominator
ipra_subst realPair [ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat]
ipra_subst imagPair [ZT.subst_mul,ZT.subst_sub]
ipra_subst squareReal [ZT.subst_mul,ZT.subst_sub,ZT.subst_ofNat]
ipra_subst squareImag [ZT.subst_mul]

theorem denominator_positive (d N : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (exponentDenominator d N) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (le_trans (by ipra_le!) hd))
    (Common.one_le_mul _ _ hN hN)

private theorem norm_sq (d : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (normNumerator d a b)) (realPair d a b a b) := by
  have hx := zabs_sq (Γ := Γ) (realCoordinate a b)
  have hy := zabs_sq (Γ := Γ) b
  apply ZT.derive
  simp only [normNumerator,realPair,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  linear_combination hx+𝔞 d*hy

/-- The signed norm of the integral principal basis is the same
quadratic form as the nonnegative radial numerator. -/
theorem integral_norm (d : PTm n) (a b : ZT n)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (normNumerator d a b))
      (ZT.ofNat (num 4)*(a*a+a*b+ZT.ofNat (basisConstant d)*(b*b))) := by
  ipra_lc [realPair,realCoordinate] ZT.toZ_eq (norm_sq (Γ := Γ) d a b)-
    (ZT.toZ Γ b)^2*natEq (basis_constant d class7)

/-- The positive native norm exponent has the exact Hermitian
polarization after translation by either signed lattice coordinate. -/
theorem lattice_norm_difference (d N : PTm n) (a b u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (normNumerator d (displace N a u) (displace N b v))-ZT.ofNat (normNumerator d a b))
      (ZT.ofNat (two*N)*realPair d a b u v+ZT.ofNat (N*N)*ZT.ofNat (normNumerator d u v)) := by
  ipra_lc [realPair,realCoordinate,displace]
    ZT.toZ_eq (norm_sq (Γ := Γ) d (displace N a u) (displace N b v))-
      ZT.toZ_eq (norm_sq (Γ := Γ) d a b)-(𝔞 N)^2*ZT.toZ_eq (norm_sq (Γ := Γ) d u v)

/-- In the original multiplier the negative signed pairing has the
orientation of Im(conj(ℓ) z) in the canonical CM basis. -/
theorem imag_orientation (a b u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (imagPair a b u v) (-ZT.ofNat two*pairing a b u v) := by
  ipra_lc [imagPair,realCoordinate,pairing]

/-- Combining the radial untwisting and the undamping yields the
real component of the holomorphic quadratic exponent. -/
theorem holomorphic_real (d : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (normNumerator d a b)-ZT.ofNat (two*d)*b*b) (squareReal d a b) := by
  ipra_lc [realPair,squareReal] ZT.toZ_eq (norm_sq (Γ := Γ) d a b)

/-- The rotation uses the same imaginary component of the
holomorphic quadratic exponent and the same signed coordinates. -/
theorem holomorphic_phase (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (phaseCorrection a b) (ZT.ofNat (num 4)*squareImag a b) := by
  ipra_lc [phaseCorrection,squareImag,realCoordinate]

#print axioms integral_norm
#print axioms lattice_norm_difference
#print axioms imag_orientation
#print axioms holomorphic_real
#print axioms holomorphic_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHermitianBasis
