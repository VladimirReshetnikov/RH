import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnMassRate

/-! # A common refinement pays for rounding all columns at once

Compare the requested ceiling at the original scale with the
allowance at a finer scale. If the refinement is at least three
times the rank, one extra unit in the total budget covers the
enclosure and ceiling losses at the finer scale. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open GaussianColumnTransfer (ceiling ceiling_spec)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed)
open RationalLogarithmRate (under paid scaled_square change_scale remaining_of_rate allowance
  scalar_ceiling under_weaken)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M m k x D q A B f : PTm n} {a t c r : ZT n}

private theorem rescale (z : ZT n) (D f : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (z * ZT.ofNat (D*f)) (ZT.ofNat f*z*ZT.ofNat D) := by
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem allowance_lower (hd : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one (D*f)) (wide : Γ ⊢[PRAAx] le (k*succ two) f)
    (h : Γ ⊢[PRAAx] rationalLE (maximum M m k) (radius m x))
    (bound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (embed x) A B)
    (ge : Γ ⊢[PRAAx] le B A) (rate : Γ ⊢[PRAAx] under A B D a)
    (size : Γ ⊢[PRAAx] under (q*(m*m)) one D t)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat k * (t + (a+a) + r + ZT.ofNat one) + ZT.ofNat one) c) :
    Γ ⊢[PRAAx] rationalLE (ceiling D r)
      (allowance (factor M m k q) (D*f) k (ZT.ofNat f*c)) := by
  have u := maximum_bound hk h rate.andE₁.andE₂ bound
  have price := change_scale hd hf (scaled_square hd u ge rate size) (rescale _ _ _)
  have base := change_scale hd hf (paid D r hd) (rescale _ _ _)
  refine scalar_ceiling hf (ceiling_spec r hd).andE₂ (under_weaken hf base ?_)
  refine remaining_of_rate hf hk price ?_
  ipra_zle 𝔞 f * zsl fit + sl wide

#print axioms allowance_lower

end LeanProofs.IPRA.Analysis.RationalColumnMass
