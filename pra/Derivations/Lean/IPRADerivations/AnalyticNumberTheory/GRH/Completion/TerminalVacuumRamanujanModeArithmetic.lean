import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumZetaCoordinate
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! The indices of the native relative trace projector: pair the
shifted trace and the target Fourier mode before summing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanModeArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open TerminalVacuumZetaCoordinate (exponent exponent_read)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

def offset (P A j : PTm n) := monus (A+P) j

ipra_subst offset

/-- Shift by the conjugate exponent, then multiply by the target mode.
The combined exponent is the input mode plus one cyclic frequency. -/
theorem paired_residue (P A i j k : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hj : Γ ⊢[PRAAx] le j P) (hk : Γ ⊢[PRAAx] le k P) :
    Γ ⊢[PRAAx] rem (succ j*exponent P k i+succ A*k) P ≐
      rem (succ j*i+offset P A j*k) P := by
  let b := succ j
  let a := succ A
  let u := b*i+a*k
  let O := offset P A j
  have pos := Common.pos_of_one_le hP
  have e₁ := exponent_read P k i hk
  have e₂ : Γ ⊢[PRAAx] O+j ≐ A+P :=
    (add_comm _ _).eqTrans (eq_add_of_le (le_trans hj (le_add_left P A))).eqSymm
  have left : Γ ⊢[PRAAx] (b*exponent P k i+a*k)+b*k ≐ P*b+u := by
    ipra_lc [u] 𝔞(b)*natEq e₁
  have right : Γ ⊢[PRAAx] (b*i+O*k)+b*k ≐ P*k+u := by
    ipra_lc [u,b,a] 𝔞(k)*natEq e₂
  exact rem_of_balanced_add pos left right (.eqRefl _) ((rem_add_mul pos b u).eqTrans (rem_add_mul pos k u).eqSymm)

private theorem add_period (P A : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rem (A+P) P ≐ rem A P := by
  have e : Γ ⊢[PRAAx] A+P ≐ P*one+A := by ipra_ring
  exact (congrAp2 remF e (.eqRefl P)).eqTrans (rem_add_mul (Common.pos_of_one_le hP) one A)

/-- At the matching mode the cycle is a literal identity frequency. -/
theorem diagonal_frequency (P A j : PTm n) (hP : Γ ⊢[PRAAx] le one P) (diag : Γ ⊢[PRAAx] j ≐ A) :
    Γ ⊢[PRAAx] rem (offset P A j) P ≐ zero := by
  have shape : Γ ⊢[PRAAx] offset P A j ≐ P := by
    unfold offset
    ipra_rw [diag,add_monus']
  exact (congrAp2 remF shape (.eqRefl P)).eqTrans
    (((congrAp2 remF (zero_add P).eqSymm (.eqRefl P)).eqTrans (add_period P zero hP)).eqTrans (rem_zero P))

/-- Different zero-based mode labels produce a nonzero reduced
frequency, including when their one-based phases use the endpoint. -/
theorem off_diagonal_frequency (P A j : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hA : Γ ⊢[PRAAx] lt A P) (hj : Γ ⊢[PRAAx] lt j P)
    (off : Γ ⊢[PRAAx] neg (j ≐ A)) :
    Γ ⊢[PRAAx] le one (rem (offset P A j) P) := by
  apply OrderTactics.one_le_of_ne_zero
  refine .impI ?_
  let O := offset P A j
  have shape := eq_add_of_le (le_trans (le_of_lt hj) (le_add_left P A))
  let Δ := (rem O P ≐ zero) :: Γ
  have remO : Δ ⊢[PRAAx] rem O P ≐ rem zero P := Prf.hyp0.eqTrans (rem_zero P).eqSymm
  have r := rem_add_congr (Common.pos_of_one_le hP.wk) (.eqRefl (rem j P)) remO
  have left := add_period (Γ := Δ) P A hP.wk
  have middle := congrAp2 (Γ := Δ) remF shape.wk (.eqRefl P)
  have right := congrAp2 (Γ := Δ) remF (add_zero j) (.eqRefl P)
  have e := (rem_small (Common.pos_of_one_le hP.wk) hj.wk).eqSymm.eqTrans
    (right.eqSymm.eqTrans (r.eqSymm.eqTrans (middle.eqSymm.eqTrans
      (left.eqTrans (rem_small (Common.pos_of_one_le hP.wk) hA.wk)))))
  exact .impE off.wk e

#print axioms paired_residue
#print axioms off_diagonal_frequency

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanModeArithmetic
