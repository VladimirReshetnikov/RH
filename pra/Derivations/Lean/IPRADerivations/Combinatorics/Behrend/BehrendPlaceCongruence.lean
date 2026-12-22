import IPRADerivations.Combinatorics.Behrend.BehrendShellSparsity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderProduct
import IPRADerivations.DiophantineNumberTheory.ThueGrid
import IPRADerivations.Foundations.ChineseRemainder

/-! Convert two congruences between squared powers of a unit into
a weighted relation on their exponents modulo its multiplicative order. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Combinatorics.BehrendPlaceCongruence

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr rem_pow_congr rem_mul_congr_both)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (ad ad_cases rem_cancel)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord mu)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow pow_of_order_dvd)
open BehrendDigitShell (embeddedCode boxClass shellRadius)
open BehrendShellSparsity (selected_shell_sparsity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_factor_cancel (g t x M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hg : Γ ⊢[PRAAx] gcd g M ≐ one)
    (same : Γ ⊢[PRAAx] rem (pw g t*x) M ≐ rem (pw g t) M) :
    Γ ⊢[PRAAx] rem x M ≐ rem one M := by
  let w := mu g M*t
  have factor : Γ ⊢[PRAAx] pw g t*pw g w ≐ pw g (ord g M*t) := by
    refine (pw_add g t w).eqSymm.eqTrans (congrPw (.eqRefl g) ?_)
    unfold w
    ipra_lc 𝔞 t * natEq (succ_eq_add_one (mu g M))
  have onePower := pow_of_order_dvd hg hM (dvd_of_eq' (Common.succ_pos (mu g M))
    (.eqRefl (ord g M*t)))
  have unitPower := (rem_of_eq (M := M) factor).eqTrans onePower
  have product := rem_mul_right_congr (pw g w) hM same
  have swap : Γ ⊢[PRAAx] x*(pw g t*pw g w) ≐ (pw g t*x)*pw g w := by ipra_ring
  exact LeanProofs.IPRA.AnalyticNumberTheory.OrderProduct.rem_cancel hM
    ((rem_of_eq swap).eqTrans (product.eqTrans unitPower)) unitPower

private theorem exponent_sum_congr (g u d M : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hg : Γ ⊢[PRAAx] gcd g M ≐ one)
    (same : Γ ⊢[PRAAx] rem (pw g (u+d)) M ≐ rem (pw g u) M) :
    Γ ⊢[PRAAx] rem d (ord g M) ≐ zero :=
  order_dvd_of_pow hg hM (power_factor_cancel g u (pw g d) M hM hg
    ((rem_of_eq (pw_add g u d).eqSymm).eqTrans same))

/-- Equal residues of powers of a unit have equal exponents modulo
the exact order of that unit. -/
theorem exponents_congruent (g u v M : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hg : Γ ⊢[PRAAx] gcd g M ≐ one)
    (same : Γ ⊢[PRAAx] rem (pw g u) M ≐ rem (pw g v) M) :
    Γ ⊢[PRAAx] rem u (ord g M) ≐ rem v (ord g M) := by
  let d := ad u v
  let O := ord g M
  have advance {Δ : List (Fm PTm n)} (j : PTm n) (hd : Δ ⊢[PRAAx] rem d O ≐ zero) :
      Δ ⊢[PRAAx] rem (j+d) O ≐ rem j O :=
    (rem_add_congr (Γ := Δ) (Common.succ_pos (mu g M))
      (.eqRefl (rem j O)) (hd.eqTrans (rem_zero O).eqSymm)).eqTrans (rem_of_eq (add_zero j))
  refine .orE (ad_cases (Γ := Γ) u v) ?_ ?_
  · have eq : ((v ≐ u+d) :: Γ) ⊢[PRAAx] v ≐ u+d := Prf.hyp0
    have sd := exponent_sum_congr g u d M hM.wk hg.wk
      ((rem_of_eq (congrPw (.eqRefl g) eq.eqSymm)).eqTrans same.wk.eqSymm)
    exact ((rem_of_eq eq).eqTrans (advance u sd)).eqSymm
  · have eq : ((u ≐ v+d) :: Γ) ⊢[PRAAx] u ≐ v+d := Prf.hyp0
    have sd := exponent_sum_congr g v d M hM.wk hg.wk
      ((rem_of_eq (congrPw (.eqRefl g) eq.eqSymm)).eqTrans same.wk)
    exact (rem_of_eq eq).eqTrans (advance v sd)

/-- A ratio agrees with a specified power up to sign after clearing its denominator. -/
def signedRatio (ℓ i first second D : PTm n) : Fm PTm n :=
  (rem second D ≐ rem (pw ℓ i*first) D) ⋎
    (rem (second+pw ℓ i*first) D ≐ zero)

/-- Both sign alternatives read back the same squared modular
identity. -/
theorem square_signed_ratio (ℓ i x y M : PTm n) (mPos : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (ratio : Γ ⊢[PRAAx] signedRatio ℓ i x y M) :
    Γ ⊢[PRAAx] rem (pw y two) M ≐ rem (pw ℓ (two*i)*pw x two) M := by
  ipra_rw [Common.pw_two y, Common.pw_double ℓ i, Common.pw_two x]
  refine .eqTrans ?_ (rem_of_eq (x := (pw ℓ i*x)*(pw ℓ i*x)) (by ipra_ring))
  exact .orE ratio (rem_mul_congr_both mPos.wk Prf.hyp0 Prf.hyp0) (rem_square_of_dvd_add Prf.hyp0)

/-- Either sign descends along divisibility of the modulus. -/
theorem reduce_signed_ratio (ℓ i x y D M : PTm n)
    (divides : Γ ⊢[PRAAx] dvd M D)
    (relation : Γ ⊢[PRAAx] signedRatio ℓ i x y D) : Γ ⊢[PRAAx] signedRatio ℓ i x y M :=
  .orE relation (.orI₁ (rem_congr_of_dvd divides.wk Prf.hyp0))
    (.orI₂ (dvd_trans_all divides.wk Prf.hyp0))

/-- Express a ratio of squared powers by clearing its denominator modulo `M`. -/
def squareRatio (g ℓ i start finish M : PTm n) : Fm PTm n :=
  rem (pw g (two*finish)) M ≐ rem (pw ℓ (two*i)*pw g (two*start)) M

private theorem raise_square_ratio (g ℓ i start finish M k : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (ratio : Γ ⊢[PRAAx] squareRatio g ℓ i start finish M) :
    Γ ⊢[PRAAx] rem (pw g ((two*k)*finish)) M ≐
      rem (pw ℓ ((two*i)*k)*pw g ((two*k)*start)) M := by
  have changeExponent (e : PTm n) : Γ ⊢[PRAAx] (two*k)*e ≐ (two*e)*k := by ipra_ring
  have power (e : PTm n) :
      Γ ⊢[PRAAx] pw g ((two*k)*e) ≐ pw (pw g (two*e)) k :=
    (congrPw (.eqRefl g) (changeExponent e)).eqTrans (pw_pow g (two*e) k).eqSymm
  have rhs := (pw_mul_bases (pw ℓ (two*i)) (pw g (two*start)) k).eqTrans
    (congrMul (pw_pow ℓ (two*i) k) (power start).eqSymm)
  exact (rem_of_eq (power finish)).eqTrans ((rem_pow_congr hM ratio k).eqTrans (rem_of_eq rhs))

/-- At offsets (i) and (a+i), the two squared ratios give the
weighted exponent congruence with weights `2a` and `2i`. -/
theorem weighted_exponent_congruence (g ℓ a i e₁ e₂ e₃ M : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hg : Γ ⊢[PRAAx] gcd g M ≐ one)
    (first : Γ ⊢[PRAAx] squareRatio g ℓ i e₁ e₂ M)
    (second : Γ ⊢[PRAAx] squareRatio g ℓ (a+i) e₁ e₃ M) :
    Γ ⊢[PRAAx] rem ((two*a+two*i)*e₂) (ord g M) ≐
      rem ((two*a)*e₁+(two*i)*e₃) (ord g M) := by
  let j := a+i
  let Y := (two*j)*e₂
  let Z := (two*i)*e₃
  let U := (two*i)*e₁
  let V := (two*j)*e₁
  have left := rem_mul_right_congr (pw g U) hM (raise_square_ratio g ℓ i e₁ e₂ M j hM first)
  have right := rem_mul_right_congr (pw g V) hM (raise_square_ratio g ℓ j e₁ e₃ M i hM second)
  have ellExponent : Γ ⊢[PRAAx] (two*i)*j ≐ (two*j)*i := by ipra_ring
  have align : Γ ⊢[PRAAx] (pw ℓ ((two*i)*j)*pw g V)*pw g U ≐
      (pw ℓ ((two*j)*i)*pw g U)*pw g V := by
    ipra_lc 𝔞 (pw g V) * 𝔞 (pw g U) * natEq (congrPw (.eqRefl _) ellExponent)
  have powers : Γ ⊢[PRAAx] rem (pw g (Y+U)) M ≐ rem (pw g (Z+V)) M :=
    (rem_of_eq (pw_add g Y U)).eqTrans
      (left.eqTrans ((rem_of_eq align).eqTrans (right.eqSymm.eqTrans (rem_of_eq (pw_add g Z V).eqSymm))))
  have residues := exponents_congruent g (Y+U) (Z+V) M hM hg powers
  have eqLeft : Γ ⊢[PRAAx] U+(two*a+two*i)*e₂ ≐ Y+U := by
    dsimp only [Y,j]
    ipra_ring
  have eqRight : Γ ⊢[PRAAx] Z+V ≐ U+((two*a)*e₁+(two*i)*e₃) := by
    dsimp only [U,V,Z,j]
    ipra_ring
  exact rem_cancel (Common.succ_pos (mu g M))
    ((rem_of_eq eqLeft).eqTrans (residues.eqTrans (rem_of_eq eqRight)))

/-- When the two exponents coincide, the ratio is one modulo `M`. -/
theorem self_square_ratio (g ℓ i e M : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hg : Γ ⊢[PRAAx] gcd g M ≐ one)
    (ratio : Γ ⊢[PRAAx] squareRatio g ℓ i e e M) :
    Γ ⊢[PRAAx] rem (pw ℓ (two*i)) M ≐ rem one M := by
  refine power_factor_cancel g (two*e) (pw ℓ (two*i)) M hM hg ?_
  exact (rem_of_eq (mul_comm _ _)).eqTrans ratio.eqSymm

/-- The exact squared place ratios of three selected Behrend codes
force their underlying digit-box indices to agree. -/
theorem selected_place_codes_equal (g ℓ a i M N H L order e₁ e₂ e₃ : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hg : Γ ⊢[PRAAx] gcd g M ≐ one)
    (hOrder : Γ ⊢[PRAAx] ord g M ≐ order)
    (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] le one (two*a)) (hi : Γ ⊢[PRAAx] le one (two*i))
    (weights : Γ ⊢[PRAAx] le (two*a+two*i) L)
    (orderBound : Γ ⊢[PRAAx] le (pw (L*H) N) order)
    (e₁Bound : Γ ⊢[PRAAx] lt e₁ (pw H N))
    (e₂Bound : Γ ⊢[PRAAx] lt e₂ (pw H N))
    (e₃Bound : Γ ⊢[PRAAx] lt e₃ (pw H N))
    (first : Γ ⊢[PRAAx] inst2 boxClass e₁ (pairT N H) ≐ shellRadius N H)
    (middle : Γ ⊢[PRAAx] inst2 boxClass e₂ (pairT N H) ≐ shellRadius N H)
    (last : Γ ⊢[PRAAx] inst2 boxClass e₃ (pairT N H) ≐ shellRadius N H)
    (ratio₁ : Γ ⊢[PRAAx] squareRatio g ℓ i
      (embeddedCode N e₁ H (L*H)) (embeddedCode N e₂ H (L*H)) M)
    (ratio₂ : Γ ⊢[PRAAx] squareRatio g ℓ (a+i)
      (embeddedCode N e₁ H (L*H)) (embeddedCode N e₃ H (L*H)) M) :
    Γ ⊢[PRAAx] e₁ ≐ e₂ ⋏ e₂ ≐ e₃ := by
  have rel := weighted_exponent_congruence g ℓ a i
    (embeddedCode N e₁ H (L*H)) (embeddedCode N e₂ H (L*H)) (embeddedCode N e₃ H (L*H))
    M hM hg ratio₁ ratio₂
  exact selected_shell_sparsity N H L order (two*a) (two*i) e₁ e₂ e₃
    hH ha hi weights orderBound e₁Bound e₂Bound e₃Bound first middle last
    ((congrAp2 remF (.eqRefl _) hOrder.eqSymm).eqTrans
      (rel.eqTrans (congrAp2 remF (.eqRefl _) hOrder)))

end LeanProofs.IPRA.Combinatorics.BehrendPlaceCongruence

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendPlaceCongruence
export LeanProofs.IPRA.Combinatorics.BehrendPlaceCongruence
  (exponents_congruent squareRatio weighted_exponent_congruence self_square_ratio
   selected_place_codes_equal)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendPlaceCongruence
