import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel
import IPRADerivations.Foundations.PowerTactics

/-! # The two principal moduli fit the cofinal weight base

If j is the binary length of the far cutoff, the near cutoff and the
product of the source modulus and the twist are at most 2^j. The field
exponent grows linearly in j, whereas the weight pays 4 j^6 bits. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPrincipalLevel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog_le_of_le_pw lt_blog_all le_of_pw_two_le)
open PrimeRemainderAdmissibleMultiple (baseExponent cutoffExponent weight_base_window)
open PrimeRemainderAdmissibleRanks (fieldExponent field_exponent_binary_bound)
open PrimeRemainderAdmissibleScale (near_power_le_far)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus)

variable {Γ : List (Fm PTm 1)}

theorem progression_le_base (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    Γ ⊢[PRAAx] le (progressionModulus s.leftModulus s.twist x) (cofinalBase s x t) := by
  let k := nearExponent t
  let a := (atNear s x t).geometry.scale
  let N := farCutoff s x t
  let j := cutoffExponent N
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) places
  ipra_rcases cofinal_guards s x t floor as ⟨⟨_,top⟩,_,_,modulus,near,ha,wide⟩
  ipra_rcases cofinal_cutoff_bounds s x t srcF srcG places as ⟨_,hq,fit,low,_⟩
  have dx : Γ ⊢[PRAAx] le (s.leftModulus*s.twist) x := by
    have twist : Γ ⊢[PRAAx] le s.twist a := le_trans (le_add_right _ _) (field_count_fits s x t large)
    exact le_trans (Common.mul_le_mul modulus twist) (le_trans (by ipra_pow_le with [ha]) near)
  have xn : Γ ⊢[PRAAx] le x N :=
    le_trans (le_base_pw (le_refl one)) (near_power_le_far a x N (succ k) one (le_of_lt top)
      (by ipra_le! with [wide]) low)
  have topN : Γ ⊢[PRAAx] le N (pw two j) := le_of_lt (lt_blog_all N)
  have size := le_trans xn topN
  have hj : Γ ⊢[PRAAx] le (num 78) j :=
    le_trans (by ipra_le! with [ha]) (le_trans (le_base_pw Common.one_le_two)
      (le_of_pw_two_le (le_trans low topN)))
  have power : Γ ⊢[PRAAx] le (two*(fieldExponent x+num 6)) (j*j) := by
    ipra_le! with [field_exponent_binary_bound (Γ := Γ) x, blog_le_of_le_pw size,
      mul_le_mul_right j hj, hj]
  have exponent : Γ ⊢[PRAAx] le (j*(two*(fieldExponent x+num 6))) (baseExponent N) :=
    le_trans (mul_le_mul_left j power) (by unfold baseExponent; ipra_pow_le with [hj])
  have bound := le_congr (.eqRefl _) (pw_pow two j _) (pw_le_pw (two*(fieldExponent x+num 6))
    (le_trans dx size))
  exact le_trans bound (le_trans (pw_le_pw_exp Common.one_le_two exponent)
    (weight_base_window _ _ hq (le_trans hq fit) fit).andE₂.andE₁)

theorem root_modulus_bounds (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    let M := pw (s.leftModulus*s.twist) (fieldExponent x+num 6)
    Γ ⊢[PRAAx] le one M ⋏ le M (cofinalBase s x t) := by
  have pos := Common.one_le_mul _ _ srcF.andE₁ (le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁)
  exact .andI (pw_one_le pos _) (le_trans (pw_le_pw_exp pos (by ipra_le!))
    (progression_le_base s x t srcF srcG large))

#print axioms progression_le_base
#print axioms root_modulus_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCofinalPrincipalLevel
