import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRadialAdd

/-! Exact change of indices for the two signed Fourier modes in the sigma addition kernel. The two parities have opposite angular signs. -/

set_option autoImplicit false
set_option maxHeartbeats 770000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityIndex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaReflectPhase (antipode)
open TerminalVacuumJacobiSummand (phaseOrder phaseIndex wave halfIndex order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "u" => ZT.ofNat one

def lane (odd : Bool) (x : ZT n) := if odd then ZT.ofNat two*x+u else ZT.ofNat two*x
def column (odd : Bool) (x y : ZT n) := if odd then x-y else x-y-u

def frequency (N : PTm n) (b p : ZT n) := ZT.ofNat N*p+ZT.ofNat two*b
def norm (w : ZT n) := zabs w*zabs w
def energy (N : PTm n) (b p : ZT n) := two*norm (frequency N b p)
def angle (N : PTm n) (a b p : ZT n) :=
  let w := frequency N b p
  ZT.ofNat two*(w*w)+ZT.ofNat (num 16*N)*p*a+ZT.ofNat (num 16)*a*b

def twist (B : PTm n) (a b i : ZT n) :=
  gaugeIndex (two*B) b+phaseIndex (two*B) (halfAddress B a) b i
def sign (odd : Bool) (N : PTm n) := if odd then antipode N else ZT.ofNat zero

theorem indices (odd : Bool) (x y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (x+y+column odd x y+u) (lane odd x) ⋏
      ZT.eq (x+y-column odd x y) (lane (!odd) y) := by
  cases odd <;> simp only [column,lane,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] <;>
    exact .andI (by ipra_lc) (by ipra_lc)

private theorem norm_eq (w : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (norm w)) (w*w) := by
  apply ZT.derive
  simp only [norm,ZT.toZ_mul,ZT.toZ_ofNat]
  exact zabs_sq w

theorem energies (odd : Bool) (N : PTm n) (b s x y : ZT n) :
    Γ ⊢[PRAAx] norm (wave N (b+s) (x+y)) + norm (wave N (b-s) (column odd x y)) ≐
      energy N b (lane odd x) + energy N s (lane (!odd) y) := by
  have p := ZT.toZ_eq (norm_eq (Γ := Γ) (wave N (b+s) (x+y)))
  have q := ZT.toZ_eq (norm_eq (Γ := Γ) (wave N (b-s) (column odd x y)))
  have r := ZT.toZ_eq (norm_eq (Γ := Γ) (frequency N b (lane odd x)))
  have t := ZT.toZ_eq (norm_eq (Γ := Γ) (frequency N s (lane (!odd) y)))
  cases odd <;> simp only [column,lane,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] at * <;>
    ipra_lc [energy,wave,frequency,halfIndex] p+q-2*r-2*t

theorem turns (odd : Bool) (B : PTm n) (a b r s x y : ZT n) :
    let N := two*B
    Γ ⊢[PRAAx] ZT.eq (twist B (a+r) (b+s) (x+y) + twist B (a-r) (b-s) (column odd x y) -
      (sign odd N+(angle N a b (lane odd x)+angle N r s (lane (!odd) y))))
      (ZT.ofNat (phaseOrder N)*x) := by
  intro N
  cases odd <;> simp only [column,lane,sign,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] <;>
    ipra_lc [N,twist,phaseIndex,gaugeIndex,halfAddress,angle,frequency,wave,halfIndex,phaseOrder,antipode]

#print axioms indices
#print axioms energies
#print axioms turns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityIndex
