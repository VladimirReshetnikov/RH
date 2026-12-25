import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockRead
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCarry
import IPRADerivations.Core.DoubleCarry

/-! # Block shifts with a matrix factor at each wrap

On block u the shift by s applies X, applies B once per wrap, and
places the result in block (s+u) mod N. The two-shift formula keeps
the two coefficient factors in their original order. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalBlockShift

open_ipra
open RationalBlockCarry (factor subst_factor)
open RationalFirstBlock (block subst_block)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F X Y B N h d s t u : PTm n}

def step (E X B N h d s u : PTm n) :=
  matEq (matMul E (block N h u) d d h)
    (matMul (block N h (rem (s+u) N)) (factor B X h (quo (s+u) N)) d h h) d h

ipra_subst step [subst_matEq,subst_matMul,subst_block,subst_factor,quo,rem]

def shifts (E X B N h d s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ step (Syn.shift E) (Syn.shift X) (Syn.shift B)
    (Syn.shift N) (Syn.shift h) (Syn.shift d) (Syn.shift s) (var 0))

ipra_subst shifts [Syn.subst_shift,Syn.shift_subst,subst_step]

theorem step_at (act : Γ ⊢[PRAAx] shifts E X B N h d s) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] step E X B N h d s u := by
  ipra_elim act at u with [hu] using [shifts,subst_step]

theorem two_steps (hN : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] lt u N)
    (e : Γ ⊢[PRAAx] shifts E X B N h d s) (f : Γ ⊢[PRAAx] shifts F Y B N h d t) :
    Γ ⊢[PRAAx] matEq (matMul (matMul E F d d d) (block N h u) d d h)
      (matMul (block N h (rem (s+rem (t+u) N) N))
        (matMul (factor B X h (quo (s+rem (t+u) N) N)) (factor B Y h (quo (t+u) N)) h h h)
        d h h) d h := by
  have hv := (div_mod_at (x := t+u) (Common.pos_of_one_le hN)).andE₂
  let V := block N h (rem (t+u) N)
  let Z := factor B Y h (quo (t+u) N)
  exact ipra_chain matEq_trans [
    matMul_assoc E F (block N h u) d d d h,
    matMul_congr_right E d d h (step_at f hu),
    matEq_symm (matMul_assoc E V Z d d h h),
    matMul_congr_left Z d h h (step_at e hv),
    matMul_assoc _ _ _ d h h h]

#print axioms subst_step
#print axioms subst_shifts
#print axioms step_at
#print axioms two_steps

end LeanProofs.IPRA.Analysis.RationalBlockShift
