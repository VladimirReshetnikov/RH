import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnGauge

/-! # Weighted maxima of column gauges

The three laws of a gauge are preserved under multiplication by
a fixed natural number and under pointwise maximum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT maxT_congr maxT_le le_maxT_l le_maxT_r mul_maxT)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n} {s t : PTm n → PTm n}

theorem Gauge.times (hs : Gauge Γ d s) (a : PTm n) :
    Gauge Γ d (fun X => a * s X) where
  congr ix iy h := congrMul (.eqRefl a) (hs.congr ix iy h)
  scale q {_} ix := (congrMul (.eqRefl a) (hs.scale q ix)).eqTrans (by ipra_ring)
  sub ix iy := le_congr (.eqRefl _) (mul_add _ _ _) (mul_le_mul_left a (hs.sub ix iy))

theorem Gauge.maximum (hs : Gauge Γ d s) (ht : Gauge Γ d t) :
    Gauge Γ d (fun X => maxT (s X) (t X)) where
  congr ix iy h := maxT_congr (hs.congr ix iy h) (ht.congr ix iy h)
  scale q {_} ix := (maxT_congr (hs.scale q ix) (ht.scale q ix)).eqTrans (mul_maxT _ _ _).eqSymm
  sub ix iy := maxT_le
    (le_trans (hs.sub ix iy) (Common.add_le_add (le_maxT_l _ _) (le_maxT_l _ _)))
    (le_trans (ht.sub ix iy) (Common.add_le_add (le_maxT_r _ _) (le_maxT_r _ _)))

#print axioms Gauge.times
#print axioms Gauge.maximum

end LeanProofs.IPRA.Analysis.RationalColumnHeight
