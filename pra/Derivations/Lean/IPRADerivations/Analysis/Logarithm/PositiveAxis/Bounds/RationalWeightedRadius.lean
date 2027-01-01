import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalWeightedWitness
import IPRADerivations.Foundations.PowerTactics

/-! # A rational radius from a bound on a squared norm

Apply the weighted witness at twice the exponent. This gives a
positive rational radius with the same two bounds on its square. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E K U V : PTm n}

def radiusNum (E K U V : PTm n) (β : ZT n) :=
  bottom (K*(two*E)) (harmonicCeiling U V K K - β)

def radiusDen (E K U V : PTm n) (β : ZT n) :=
  top (K*(two*E)) (harmonicCeiling U V K K - β)

ipra_subst [radiusNum,radiusDen] [subst_bottom,subst_top,ZT.subst_sub,subst_harmonicCeiling]

theorem weighted_radius (β : ZT n) (he : Γ ⊢[PRAAx] le one E)
    (hk : Γ ⊢[PRAAx] le one K) (hu : Γ ⊢[PRAAx] le one U) (hv : Γ ⊢[PRAAx] le one V) :
    let A := radiusNum E K U V β
    let B := radiusDen E K U V β
    Γ ⊢[PRAAx] le one A ⋏ le one B ⋏
      under (pw (A*A) E*U) (pw (B*B) E*V) K β ⋏
      under (pw (B*B) E*V) (pw (A*A) E*U) K (ZT.ofNat (num 4)-β) := by
  intro A B
  have hp := Common.one_le_mul _ _ Common.one_le_two he
  have src := (paid _ (harmonicCeiling U V K K - β) (Common.one_le_mul _ _ hk hp)).andE₁
  have h := weighted_witness β hp hk hu hv
  have sq (a b : PTm n) : Γ ⊢[PRAAx] pw a (two*E)*b ≐ pw (a*a) E*b := by ipra_pow_eq
  exact .andI src.andE₂ (.andI src.andE₁ (.andI
    (under_congr hk (sq A U) (sq B V) (.eqRefl _) (by ipra_ring) h.andE₁)
    (under_congr hk (sq B V) (sq A U) (.eqRefl _) (by ipra_ring) h.andE₂)))

#print axioms subst_radiusNum
#print axioms subst_radiusDen
#print axioms weighted_radius

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
