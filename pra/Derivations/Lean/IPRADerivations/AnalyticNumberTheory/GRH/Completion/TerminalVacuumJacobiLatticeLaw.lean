import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSummand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumPeriodPhase

/-! A lattice shift `u,v` changes the Hermitian-normalized Jacobi term
by a common phase. The signed numerator splits into the degree-one
characteristic `u*(1+v)` and the negative Riemann pairing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLatticeLaw

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder subst_remainder)
open CharacterRootObservation (rootSample subst_rootSample)
open TerminalVacuumJacobiSummand (wave halfIndex phaseIndex phaseOrder subst_phaseOrder)
open TerminalVacuumPeriodPhase (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def displace (N : PTm n) (a u : ZT n) := a+ZT.ofNat N*u

def characteristic (u v : ZT n) := u+u*v

def multiplierIndex (N : PTm n) (a b u v : ZT n) :=
  ZT.ofNat (num 8*N)*(ZT.ofNat N*characteristic u v-pairing a b u v)

def multiplier (p N : PTm n) (a b u v : ZT n) :=
  rootSample p (phaseOrder N) (remainder (multiplierIndex N a b u v) (phaseOrder N))

ipra_subst displace [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst characteristic [ZT.subst_add,ZT.subst_mul]

theorem subst_multiplierIndex {m : ℕ} (σ : Fin n → PTm m) (N : PTm n) (a b u v : ZT n) :
    (multiplierIndex N a b u v).subst σ =
      multiplierIndex (Syn.subst σ N) (a.subst σ) (b.subst σ) (u.subst σ) (v.subst σ) := by
  simp only [multiplierIndex,pairing,ZT.subst_mul,ZT.subst_ofNat,ZT.subst_sub,subst_characteristic,PTm.subst_mul,PTm.subst_num]

theorem subst_multiplier {m : ℕ} (σ : Fin n → PTm m) (p N : PTm n) (a b u v : ZT n) :
    Syn.subst σ (multiplier p N a b u v) =
      multiplier (Syn.subst σ p) (Syn.subst σ N) (a.subst σ) (b.subst σ) (u.subst σ) (v.subst σ) := by
  simp only [multiplier,subst_rootSample,subst_phaseOrder,subst_remainder,subst_multiplierIndex]

/-- Moving the integer frequency by the second lattice coordinate
restores the exact Gaussian radial argument. -/
theorem wave_lattice_shift (N : PTm n) (b i j v : ZT n) (e : Γ ⊢[PRAAx] ZT.eq (i+v) j) :
    Γ ⊢[PRAAx] ZT.eq (wave N (displace N b v) i) (wave N b j) := by
  ipra_lc [wave,halfIndex,displace] (2*Groth.ι (Q.mk Γ N))*ZT.toZ_eq e

/-- The character-specific phase is independent of the frequency
index. The remaining signed index difference counts full turns. -/
theorem phase_lattice_shift (N : PTm n) (a b i j u v : ZT n) (e : Γ ⊢[PRAAx] ZT.eq (i+v) j) :
    Γ ⊢[PRAAx] ZT.eq
      (phaseIndex N (displace N a u) (displace N b v) i -
        (multiplierIndex N a b u v+phaseIndex N a b j)) (ZT.ofNat (phaseOrder N)*(i*u)) := by
  have algebra : Γ ⊢[PRAAx] ZT.eq
      (phaseIndex N (displace N a u) (displace N b v) i -
        (multiplierIndex N a b u v+phaseIndex N a b (i+v))) (ZT.ofNat (phaseOrder N)*(i*u)) := by
    ipra_lc [phaseIndex,wave,halfIndex,phaseOrder,displace,multiplierIndex,pairing,characteristic]
  apply ZT.derive
  have agree : ZT.toZ Γ (phaseIndex N a b (i+v)) = ZT.toZ Γ (phaseIndex N a b j) := by
    simp only [phaseIndex,wave,halfIndex,ZT.toZ_mul,ZT.toZ_add]
    rw [← ZT.toZ_add i v,ZT.toZ_eq e]
  have original := ZT.toZ_eq algebra
  simp only [ZT.toZ_add,ZT.toZ_sub] at original ⊢
  rw [← agree]
  exact original

#print axioms wave_lattice_shift
#print axioms phase_lattice_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLatticeLaw
