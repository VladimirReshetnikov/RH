import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPrecision

/-! # The cost of rounding a signed logarithm

For a positive fraction a/b, the rounded upper bound on D log(a/b)
also gives an upper bound on D log(b/a) after negation and addition
of two. One unit pays for the enclosure and one for the ceiling. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogInterval
  (eb hiN hiD loN loD hiD_pos loD_pos)
open LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_bounds)
open PolynomialBisection (zle_scale_cancel)
open private select_zero select_one from
  IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCeiling

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b e D : PTm n}

private theorem other_endpoint {x y z : ZT n} {u v : PTm n}
    (hu : Γ ⊢[PRAAx] le one u)
    (width : Γ ⊢[PRAAx] zle (x*ZT.ofNat v + y*ZT.ofNat u) (ZT.ofNat (u*v)))
    (hz : Γ ⊢[PRAAx] ZT.eq (zceil x u) z) :
    Γ ⊢[PRAAx] zle y ((ZT.ofNat two - z)*ZT.ofNat v) := by
  apply zle_scale_cancel hu
  have h := (zceil_bounds x u hu).andE₂
  ipra_zle zsl width + 𝔞 v*zsl h + 𝔞 v with 𝔞 (u*v)*ZT.toZ_eq hz

private theorem gap {A B X Y : PTm n}
    (h : Γ ⊢[PRAAx] le (D*(A*Y)) (D*(B*X)+X*Y)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (A*D)*ZT.ofNat Y + (-(ZT.ofNat (B*D)))*ZT.ofNat X)
      (ZT.ofNat (X*Y)) ⋏
      zle ((-(ZT.ofNat (B*D)))*ZT.ofNat X + ZT.ofNat (A*D)*ZT.ofNat Y)
      (ZT.ofNat (Y*X)) :=
  .andI (by ipra_zle sl h) (by ipra_zle sl h)

theorem rounded_reciprocal (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le (exponentBound a b) e) :
    let K := precision D e
    Γ ⊢[PRAAx] under b a D (ZT.ofNat two - rounded a b K D) := by
  intro K
  ipra_cases (lt_or_le b a) as [gt,le] with [ha,hb,hd,he]
  · have ge := le_of_lt gt
    have sel := Common.one_le_monus_of_lt b a gt
    have w := precision_width D hb ge (le_trans (le_add_right _ _) he)
    apply under_of_robin_le_one b a K D _ hb ge hd
    exact other_endpoint (Common.one_le_of_pos (hiD_pos hb ge K)) (gap w).andE₁
      (select_zero _ _ sel)
  · have sel := Common.monus_one_of_zero (a := monus a b) le
    have w := precision_width D ha le (le_trans (le_add_left _ _) he)
    apply under_of_robin_ge_one b a K D _ ha le hd
    exact other_endpoint (Common.one_le_of_pos (loD_pos ha le K)) (gap w).andE₂
      (select_one _ _ sel)

#print axioms rounded_reciprocal

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
