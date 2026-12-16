import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkGrowth

/-! # Upper moment comparison

Seven powers per place come from the level cap. Two cover the coordinate,
factorial and mass costs, leaving five in the upper dimension estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio (source scale unipotent places)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem level_power (b M N k f ρ P Q : PTm n)
    (cap : Γ ⊢[PRAAx] le (pw N (two*f)*pw b (num 14*f)*pw Q two)
      (pw (pw M (places ρ f)*P) two)) :
    Γ ⊢[PRAAx] le (pw (pw N k) f*pw b (num 7*(k*f))*pw Q k)
      (pw M (places ρ f*k)*pw P k) :=
  Common.le_of_sq_le (le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw k cap))

private theorem places_power (M k f ρ : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le (pw M (places ρ f*k)) (pw M (k*f)*unipotent M f ρ k) := by
  unfold places unipotent
  refine le_congr (.eqRefl _) (pw_add _ _ _) (pw_le_pw_exp hm ?_)
  ipra_le 𝔞 f*𝔞 ρ*(2*𝔞 ρ+1)

/-- Keep the entire level power for a frame integral. -/
theorem full_upper_moment (b M N k f ρ C X Y P Q t : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (cap : Γ ⊢[PRAAx] le (pw N (two*f)*pw b (num 14*f)*pw Q two)
      (pw (pw M (places ρ f)*P) two))
    (mass : Γ ⊢[PRAAx] le (X*pw P k) (Y*pw Q k*pw (fact (pred k)) f*pw b t))
    (price : Γ ⊢[PRAAx] le (scale k f C*pw b t) (pw b (two*(k*f)))) :
    Γ ⊢[PRAAx] le (pw (pw b (num 5)) (k*f)*(pw (pw N k) f*C*X))
      (pw M (k*f)*(unipotent M f ρ k*Y)) := by
  unfold scale at price
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le hb (two*(k*f))) (pw_one_le hq k))
  have h := level_power b M N k f ρ P Q cap
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_right (C*X) h)) ?_
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left (pw M (places ρ f*k)*C) mass)) ?_
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_right (Y*pw Q k) (Common.mul_le_mul (places_power M k f ρ hm) price))

theorem upper_moment (b M N k f ρ C X Y P Q t : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (cap : Γ ⊢[PRAAx] le (pw N (two*f)*pw b (num 14*f)*pw Q two)
      (pw (pw M (places ρ f)*P) two))
    (mass : Γ ⊢[PRAAx] le (X*pw P k) (Y*pw Q k*pw (fact (pred k)) f*pw b t))
    (price : Γ ⊢[PRAAx] le (scale k f C*pw b t) (pw b (two*(k*f)))) :
    Γ ⊢[PRAAx] le (pw (pw b (num 5)) (k*f)*source N k f C X)
      (pw M (k*f)*(unipotent M f ρ k*Y)) := by
  have h : Γ ⊢[PRAAx] le (pred (pw N k)) (pw N k) :=
    le_congr ((monus_succ _ zero).eqTrans (congrPred (monus_zero _))) (.eqRefl _)
      (Common.monus_le_self _ one)
  exact le_trans (mul_le_mul_left _ (mul_le_mul_right X (mul_le_mul_right C (pw_le_pw f h))))
    (full_upper_moment b M N k f ρ C X Y P Q t hq hb hm cap mass price)

/-- Only the common denominator W must be positive. -/
theorem cancel_upper (G d L B F H U V Y W T : PTm n)
    (hw : Γ ⊢[PRAAx] le one W)
    (bessel : Γ ⊢[PRAAx] le (H*U) B)
    (src : Γ ⊢[PRAAx] le (d*W) (H*V))
    (tgt : Γ ⊢[PRAAx] le (G*Y) (L*W))
    (ratio : Γ ⊢[PRAAx] le (F*V) (T*(U*Y))) :
    Γ ⊢[PRAAx] le (F*(G*(d*d))) (T*(L*(B*d))) := by
  apply Common.mul_cancel_le hw
  ipra_le 𝔞 F*𝔞 G*𝔞 d*sl src + 𝔞 G*𝔞 d*𝔞 H*sl ratio +
    𝔞 T*𝔞 H*𝔞 U*𝔞 d*sl tgt + 𝔞 T*𝔞 L*𝔞 d*𝔞 W*sl bessel

theorem upper_ratio (G d L B H W b M N k f ρ C X Y P Q t : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (cap : Γ ⊢[PRAAx] le (pw N (two*f)*pw b (num 14*f)*pw Q two)
      (pw (pw M (places ρ f)*P) two))
    (mass : Γ ⊢[PRAAx] le (X*pw P k) (Y*pw Q k*pw (fact (pred k)) f*pw b t))
    (price : Γ ⊢[PRAAx] le (scale k f C*pw b t) (pw b (two*(k*f))))
    (hw : Γ ⊢[PRAAx] le one W)
    (bessel : Γ ⊢[PRAAx] le (H*unipotent M f ρ k) B)
    (src : Γ ⊢[PRAAx] le (d*W) (H*source N k f C X))
    (tgt : Γ ⊢[PRAAx] le (G*Y) (L*W)) :
    Γ ⊢[PRAAx] le (pw (pw b (num 5)) (k*f)*(G*(d*d))) (pw M (k*f)*(L*(B*d))) :=
  cancel_upper G d L B _ H _ _ Y W _ hw bessel src tgt
    (upper_moment b M N k f ρ C X Y P Q t hq hb hm cap mass price)

#print axioms full_upper_moment
#print axioms upper_moment
#print axioms cancel_upper
#print axioms upper_ratio

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
