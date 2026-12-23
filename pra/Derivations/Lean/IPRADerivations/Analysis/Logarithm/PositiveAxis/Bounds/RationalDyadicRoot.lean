import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Core.Division
import IPRADerivations.Foundations.PowerTactics

/-! # A dyadic majorant for a positive rational root

For each input x, the binary length divided by the degree selects
two consecutive dyadic numbers whose e-th powers bracket 2x.
Taking the upper choice for the numerator and the lower choice for
the denominator bounds the root within a factor of four. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_double subst_binaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rootTop (a e : PTm n) := pw two (succ (quo (binaryLength a) e))

def rootBottom (b e : PTm n) := pw two (quo (binaryLength b) e)

ipra_subst rootTop [pw,quo,subst_binaryLength]
ipra_subst rootBottom [pw,quo,subst_binaryLength]

theorem dyadic_root_window (x e : PTm n)
    (hx : Γ ⊢[PRAAx] le one x) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le (pw (rootBottom x e) e) (two*x) ⋏
      le (two*x) (pw (rootTop x e) e) := by
  let k := binaryLength x
  have pos := Common.pos_of_one_le he
  have lo := Division.quo_mul_le (x := k) pos
  have hi : Γ ⊢[PRAAx] le (succ k) (succ (quo k e)*e) :=
    le_congr (.eqRefl _) (mul_comm _ _) (Division.lt_mul_succ_quo (x := k) pos)
  refine .andI ?_ ?_
  · exact le_trans (le_congr (pw_pow _ _ _).eqSymm (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two lo)) (binary_length_double x hx)
  · exact le_trans (mul_le_mul_left two (binary_length_correct x).andE₁)
      (le_congr ((pw_succ two k).eqTrans (mul_comm _ _)) (pw_pow _ _ _).eqSymm
        (pw_le_pw_exp Common.one_le_two hi))

private theorem consecutive (x e : PTm n) :
    Γ ⊢[PRAAx] pw (rootTop x e) e ≐ pw two e*pw (rootBottom x e) e :=
  (congrAp2 powF (.eqRefl e) ((pw_succ two (quo (binaryLength x) e)).eqTrans
    (mul_comm _ _))).eqTrans (pw_mul_bases _ _ _)

theorem dyadic_root (a b e : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e) :
    let A := rootTop a e
    let B := rootBottom b e
    Γ ⊢[PRAAx] le one A ⋏ le one B ⋏ le (a*pw B e) (b*pw A e) ⋏
      le (b*pw A e) (pw two (two*e)*a*pw B e) := by
  intro A B
  have u := dyadic_root_window a e ha he
  have v := dyadic_root_window b e hb he
  refine .andI (pw_one_le Common.one_le_two _)
    (.andI (pw_one_le Common.one_le_two _) (.andI ?_ ?_))
  · exact le_trans (mul_le_mul_left a v.andE₁)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left b u.andE₂))
  · have top : Γ ⊢[PRAAx] le (pw A e) (pw two e*(two*a)) :=
      le_congr (consecutive a e).eqSymm (.eqRefl _) (mul_le_mul_left (pw two e) u.andE₁)
    have bottom : Γ ⊢[PRAAx] le (two*b) (pw two e*pw B e) :=
      le_congr (.eqRefl _) (consecutive b e) v.andE₂
    exact le_trans (mul_le_mul_left b top) (le_congr (by ipra_ring) (by ipra_pow_eq)
      (mul_le_mul_left (pw two e*a) bottom))

#print axioms dyadic_root_window
#print axioms dyadic_root

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
