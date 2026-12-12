import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSummand

/-! Clear the split between the actual Hermitian-normalized summand
and the holomorphic Jacobi summand on a bounded vertical band.
The fixed Gaussian damping makes the holomorphic summand's real
argument a nonnegative rational. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeCoordinates

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq subst_zabs)
open TerminalVacuumJacobiSummand (halfIndex wave phaseIndex subst_halfIndex subst_wave)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def base (N : PTm n) (i : ZT n) := ZT.ofNat N*halfIndex i

def phaseCorrection (a b : ZT n) :=
  ZT.ofNat (num 4)*(b*b)+ZT.ofNat (num 8)*(a*b)

def holomorphicIndex (N : PTm n) (a b i : ZT n) :=
  base N i*base N i+ZT.ofNat (num 4)*b*base N i+ZT.ofNat (num 8*N)*halfIndex i*a

def radialCorrection (H : PTm n) (b : ZT n) := num 4*monus (H*H) (zabs b*zabs b)

def radialSquare (N H : PTm n) (b i : ZT n) :=
  let W := zabs (wave N b i)
  W*W+radialCorrection H b

ipra_subst base [ZT.subst_mul,ZT.subst_ofNat]
ipra_subst phaseCorrection [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst holomorphicIndex [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
@[simp] theorem subst_radialCorrection {m : ℕ} (σ : Fin n → PTm m) (H : PTm n) (b : ZT n) :
    Syn.subst σ (radialCorrection H b) = radialCorrection (Syn.subst σ H) (b.subst σ) := by
  simp only [radialCorrection,PTm.subst_mul,PTm.subst_num,PTm.subst_monus,subst_zabs]

@[simp] theorem subst_radialSquare {m : ℕ} (σ : Fin n → PTm m) (N H : PTm n) (b i : ZT n) :
    Syn.subst σ (radialSquare N H b i) = radialSquare (Syn.subst σ N) (Syn.subst σ H) (b.subst σ) (i.subst σ) := by
  unfold radialSquare
  rw [PTm.subst_add,PTm.subst_mul,subst_zabs,subst_wave,subst_radialCorrection]

/-- Removing the gauge phase leaves the real exponent of the
holomorphic Fourier mode at the same signed frequency. -/
theorem phase_split (N : PTm n) (a b i : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (-phaseCorrection a b+phaseIndex N a b i) (holomorphicIndex N a b i) := by
  ipra_lc [phaseCorrection,phaseIndex,holomorphicIndex,base,wave,halfIndex]

/-- The natural cleared radial time is exactly the real exponent of
the holomorphic mode after applying the fixed damping for the band. -/
theorem radial_split (N H : PTm n) (b i : ZT n) (h : Γ ⊢[PRAAx] le (zabs b) H) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (radialSquare N H b i))
      (base N i*base N i+ZT.ofNat (num 4)*b*base N i+ZT.ofNat (num 4*(H*H))) := by
  let B := zabs b
  let W := wave N b i
  have fit := Common.mul_le_mul h h
  have rest := natEq (eq_add_of_le fit)
  have bSq := zabs_sq (Γ := Γ) b
  have wSq := zabs_sq (Γ := Γ) W
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,radialSquare,radialCorrection] at *
  ipra_simps
  have read : (𝔞(monus W.pos W.neg)+𝔞(monus W.neg W.pos))*
      (𝔞(monus W.pos W.neg)+𝔞(monus W.neg W.pos)) = ZT.toZ Γ W*ZT.toZ Γ W := by
    simpa only [zabs,Q.mk_add,map_add] using wSq
  rw [read]
  simp only [W,wave,base,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  linear_combination -4*rest-4*bSq

#print axioms phase_split
#print axioms radial_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeCoordinates
