import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Core.Division
import IPRADerivations.Core.SpecializeTactic

/-! Unit amplitude bounds at both coordinates of a flattened theta pair. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAmplitudes

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitAmplitudes (f : PTm 2) (N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) one one)

ipra_subst unitAmplitudes [Syn.subst_shift, Syn.shift_subst]

theorem amplitude_at (f : PTm 2) (N x i : PTm n) (h : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] bounded (inst2 f i x) one one := by
  ipra_specialize h at i as amplitude with [hi] using [subst_inst2]
  exact amplitude

theorem pair_amplitudes (f : PTm 2) (N x i : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i (N*N)) (h : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] bounded (inst2 f (quo i N) x) one one ⋏ bounded (inst2 f (rem i N) x) one one := by
  have divisor := Common.pos_of_one_le hN
  exact .andI (amplitude_at f N x _ h (Division.quo_lt_of_lt_mul divisor hi))
    (amplitude_at f N x _ h (div_mod_at (x := i) divisor).andE₂)

#print axioms pair_amplitudes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaAmplitudes
