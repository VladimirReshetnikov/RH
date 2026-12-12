import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselFactorials
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkRoot

/-! Compare the two-weight Bessel degree with the envelope used in
the link estimate. Each place contributes m columns of differences
divided by (k−1)! through (k+m−2)!. The chosen weights have u copies
of b and f−u copies of w. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselDegree

open_ipra
open SpreadBesselColumns (extra numerator bound)
open SpreadBesselFactorials (series split)
open SpreadLinkRoot (weights)
open SpreadLinkRatio (degree lifts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (k m b w H u f : PTm n) :=
  pw (numerator k m b H) u * pw (numerator k m w H) (monus f u)

def envelope (k m b w H u f Y J : PTm n) :=
  le (Y*pw (series (pred k) m) f) (J*product k m b w H u f)

ipra_subst product
ipra_subst envelope

theorem upper (k m b w H u f : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hw : Γ ⊢[PRAAx] le one w) (wb : Γ ⊢[PRAAx] le w b)
    (hu : Γ ⊢[PRAAx] le u f) (small : Γ ⊢[PRAAx] le (two*m*extra k m H) w) :
    Γ ⊢[PRAAx] le (product k m b w H u f)
      (pw (weights b w u f) (m*(k+m))*pw two (f*(k+m))) := by
  have marked := bound k m b H hk (le_trans hw wb) (le_trans small wb)
  have off := bound k m w H hk hw small
  unfold weights product
  exact le_congr (.eqRefl _) (by ipra_pow_eq with [eq_add_of_le hu])
    (Common.mul_le_mul (pw_le_pw u marked) (pw_le_pw (monus f u) off))

theorem estimate (k ρ b w H u f Y J : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hw : Γ ⊢[PRAAx] le one w) (wb : Γ ⊢[PRAAx] le w b)
    (hu : Γ ⊢[PRAAx] le u f)
    (small : Γ ⊢[PRAAx] le (two*lifts ρ*extra k (lifts ρ) H) w)
    (h : Γ ⊢[PRAAx] envelope k (lifts ρ) b w H u f Y J) :
    Γ ⊢[PRAAx] degree (weights b w u f) one k f ρ Y J (series k (pred (lifts ρ))) := by
  have hm : Γ ⊢[PRAAx] le one (lifts ρ) := by unfold lifts; ipra_le!
  have e := split _ _ hk hm
  have v := le_trans h (mul_le_mul_left J (upper _ _ _ _ _ _ _ hk hw wb hu small))
  dsimp only [degree]
  ipra_rw [e] at v using [subst_series]
  ipra_rw [pw_base_one]
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) v

#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselDegree
