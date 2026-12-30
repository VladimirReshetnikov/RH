import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalReciprocalCeilingRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmSign

/-! # Combining logarithmic bounds for two groups of columns

One denominator T applies to the entire product and another factor R
to each of the first x columns. The y remaining columns use a separate
rate. Clearing the logarithmic scales before comparing the product
avoids rounding either column rate at a new precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalMetric (bounded)
open RationalDivision (divide)
open RationalGaussianEmbedding (embed bounded_embed_iff)
open RationalIntegerNormalization (normalize)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F D K : PTm n}

theorem under_drop_factor {X Y B : PTm n} {s t : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one B) (hf : Γ ⊢[PRAAx] le one F)
    (rate : Γ ⊢[PRAAx] under X Y (D*(B*F)) s)
    (cmp : Γ ⊢[PRAAx] zle s (ZT.ofNat B*t)) :
    Γ ⊢[PRAAx] under X Y (D*F) t := by
  refine under_scaled (Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hb hf))
    (Common.one_le_mul _ _ hd hf) rate ?_
  ipra_zle 𝔞 (D*F)*zsl cmp

theorem inverse_columns (x y : PTm n) {T R a b u v : PTm n} {t g : PTm n} {s c : ZT n}
    (he : Γ ⊢[PRAAx] le one E) (hf : Γ ⊢[PRAAx] le one F)
    (whole : Γ ⊢[PRAAx] under one T F (-ZT.ofNat t))
    (each : Γ ⊢[PRAAx] under one R F (-ZT.ofNat g))
    (first : Γ ⊢[PRAAx] under b a (E*F) s) (rest : Γ ⊢[PRAAx] under v u one c) :
    Γ ⊢[PRAAx] under (pw b x * pw v y) (T*(pw (R*a) x * pw u y)) (E*F)
      (ZT.ofNat x*s + ZT.ofNat (E*F*y)*c - ZT.ofNat (E*(t+x*g))) := by
  have hd := Common.one_le_mul _ _ he hf
  have base := change_scale (b := -ZT.ofNat (E*t)) hf hd whole (by ipra_ring)
  have row := change_scale (b := -ZT.ofNat (E*g)) hf hd each (by ipra_ring)
  have extra := change_scale (b := ZT.ofNat (E*F)*c) (le_refl one) hd rest (by ipra_ring)
  have h := product hd base (product hd (power x hd (product hd row first)) (power y hd extra))
  exact under_congr hd ((one_mul _).eqTrans
    (congrMul (congrAp2 powF (.eqRefl x) (one_mul b)) (.eqRefl _)))
    (.eqRefl _) (.eqRefl _) (by ipra_ring) h

theorem bounded_divide_of_rates {X U V : PTm n} {σ price c : ZT n}
    (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le one F) (he : Γ ⊢[PRAAx] le one E)
    (hk : Γ ⊢[PRAAx] le one K)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf X)) (denominatorOf X) (D*F) σ)
    (inv : Γ ⊢[PRAAx] under V U (E*F) c)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat (K*E)*σ +
      ZT.ofNat D*(ZT.ofNat F*(price+ZT.ofNat one)+ZT.ofNat K*c)) (ZT.ofNat zero)) :
    let y := normalize (ZT.ofNat (bottom (K*E) price)) (top (K*E) price)
    Γ ⊢[PRAAx] bounded (embed (divide X y)) U V := by
  intro y
  have ht := Common.one_le_mul _ _ hd hf
  have hi := Common.one_le_mul _ _ he hf
  have rate := under_divide_ceiling (X := X) (price := price) (c := -c)
    ht (Common.one_le_mul _ _ hk he) hi hx (by ipra_zle 𝔞 (E*F)*zsl fit)
  exact (bounded_embed_iff _ _ inv.andE₁.andE₁).iffMpr
    (cross_le_of_under_nonpos hi rate inv (by ipra_zle 0))

theorem bounded_divide_of_joint_rate {X U V e r : PTm n} {σ price s c upper : ZT n}
    (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le one F) (he : Γ ⊢[PRAAx] le one E)
    (hk : Γ ⊢[PRAAx] le one K)
    (hx : Γ ⊢[PRAAx] under (zabs (numeratorOf X)) (denominatorOf X) (D*F) σ)
    (inv : Γ ⊢[PRAAx] under V U (E*F) (ZT.ofNat (e*r)*s-c))
    (joint : Γ ⊢[PRAAx] zle (ZT.ofNat F*(price+ZT.ofNat one) + ZT.ofNat (K*e*r)*s) upper)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat (K*E)*σ + ZT.ofNat D*upper) (ZT.ofNat (D*K)*c)) :
    let d := normalize (ZT.ofNat (bottom (K*E) price)) (top (K*E) price)
    Γ ⊢[PRAAx] bounded (embed (divide X d)) U V := by
  refine bounded_divide_of_rates (X := X) (price := price) hd hf he hk hx inv ?_
  ipra_zle zsl fit + 𝔞 D*zsl joint

#print axioms under_drop_factor
#print axioms inverse_columns
#print axioms bounded_divide_of_rates
#print axioms bounded_divide_of_joint_rate

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
