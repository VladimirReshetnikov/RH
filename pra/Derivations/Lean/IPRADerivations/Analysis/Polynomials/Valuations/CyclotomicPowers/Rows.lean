import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Profiles
import IPRADerivations.Analysis.Polynomials.Valuations.PrefixExcess

/-!
# A common prefix of the grids for different exponents

At level h use only the first p^(h−M) columns for all exponents
1≤j≤M. Each omitted entry is still at least the row target, so the
excess budget survives restriction to this shorter interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CyclotomicAverage (valid charge clipped clipped_at params subst_params total_bound)
open CyclotomicMatrix (gauss last)
open PrimePowerGauss (denom denom_pos)
open RationalCyclotomicLattice (action)
open RationalMatrixHorner (input integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h h' M N x j G r L : PTm n}

def width (p h M : PTm n) := pw p (monus h M)
ipra_subst width

def rowData (p U m H h N x j G : PTm n) :=
  params p (turn p U m j) m H (down p h j) N x zero G
ipra_subst rowData [subst_params,subst_turn,subst_down]

theorem charge_mono (hp : Γ ⊢[PRAAx] le two p) (s : Γ ⊢[PRAAx] le h' h) :
    Γ ⊢[PRAAx] valLE (charge p h') (charge p h) := by
  have d := denom_pos h hp
  have e := denom_pos h' hp
  refine valLE_trans (valNatMul_valFin _ _ e).andE₁ (valLE_trans (valLE_valFin _ _ _ _ e d ?_)
    (valNatMul_valFin _ _ d).andE₂)
  unfold denom
  ipra_le 𝔞 (pw p h * pw p h' * p * pred p)*sl s

theorem row_bound (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] integral input p m N x)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le (M+L) h) (hi : Γ ⊢[PRAAx] le h H)
    (f : Γ ⊢[PRAAx] valIsFin G) (t : Γ ⊢[PRAAx] valLE (gauss input p U m H x N r L) G) :
    Γ ⊢[PRAAx] valLE (valSum clipped (width p h M) (rowData p U m H h N x j G))
      (valAdd (valNatMul (width p h M) G) (valNatMul (last input p U m H x N h) (charge p h))) := by
  have hm := le_trans (le_add_right _ _) lo
  have pref := prefix_le hp.andE₁ hj b hm
  have h' := down_le p h j (Γ := Γ)
  have l : Γ ⊢[PRAAx] le L (monus h M) := by ipra_le sl lo with -natEq (eq_add_of_le hm)
  have v : Γ ⊢[PRAAx] valid p (turn p U m j) m H (down p h j) N x :=
    .andI hp (.andI (turn_action hp s hj) (.andI (le_trans h' hi) (.andI hN a)))
  have e := down_profile hp s hN a hj hr hL (le_trans l pref) f t
  refine valSum_prefix_excess (pw_le_pw_exp (le_trans Common.one_le_two hp.andE₁) pref) f ?_
    (valLE_trans (total_bound v e.andE₁) (valAdd_mono (valLE_refl _) (valLE_trans
      (valNatMul_le_of_le_nat _ e.andE₂) (valNatMul_mono _ (charge_mono hp.andE₁ h')))))
  ipra_enter [hi] using [subst_valLE,subst_inst2,subst_rowData]
  unfold rowData
  ipra_rw [clipped_at] using [subst_valLE]
  exact valClip_lower _ _ _

#print axioms charge_mono
#print axioms row_bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
