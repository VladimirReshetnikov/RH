import IPRADerivations.Analysis.Geometry.Distances.GaussianRelativeNormTriangle

/-! Squared energy of four Gaussian neighbors, with the exact defect
budget needed by a finite perturbed maximum principle. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianAxialEnergy

open_ipra
open ComplexLogarithmRemainder (add scale normSq normSq_eval normSq_scale)
open GaussianRootAlgebra (sub re_add im_add re_sub im_sub)
open GaussianRelativeNormTriangle (dot absDot dot_value relative_dot signed_le_absolute)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def axialSum (r l u v : PTm n) : PTm n := add (add r l) (add u v)

def axialEnergy (r l u v : PTm n) : PTm n := (normSq r+normSq l)+(normSq u+normSq v)

theorem parallelogram (x y : PTm n) :
    Γ ⊢[PRAAx] normSq (add x y)+normSq (sub x y) ≐ two*(normSq x+normSq y) := by
  ipra_lc [normSq_eval, re_add, im_add, re_sub, im_sub]

theorem pair_energy (x y : PTm n) :
    Γ ⊢[PRAAx] le (normSq (add x y)) (two*(normSq x+normSq y)) :=
  le_of_eq_add (d := normSq (sub x y)) (parallelogram x y).eqSymm

/-- The squared norm of the four neighbors' sum is at most four times
their summed squared norms. -/
theorem sum_energy (r l u v : PTm n) :
    Γ ⊢[PRAAx] le (normSq (axialSum r l u v)) (num 4*axialEnergy r l u v) := by
  have pairs := add_le_add₂ (pair_energy (Γ := Γ) r l) (pair_energy u v)
  exact le_trans (pair_energy (add r l) (add u v))
    (le_congr (.eqRefl _) (by unfold axialEnergy; ipra_ring) (mul_le_mul_left two pairs))

/-- The norm loss from u to v is paid by twice the absolute dot product
of u with the actual error u-v. -/
theorem squared_drop (u v : PTm n) :
    Γ ⊢[PRAAx] le (normSq u) (normSq v+two*absDot u (sub u v)) := by
  let e := sub u v
  let s := dot u e
  let d := monus ((ZT.ofNat (absDot u e)).pos+s.neg) (s.pos+(ZT.ofNat (absDot u e)).neg)
  have h : ZT.toZ Γ s+𝔞(d) = ZT.toZ Γ (ZT.ofNat (absDot u e)) :=
    zle_toZ (signed_le_absolute s)
  change ZT.toZ Γ (dot u e)+𝔞(d) = ZT.toZ Γ (ZT.ofNat (absDot u e)) at h
  rw [dot_value, ZT.toZ_ofNat] at h
  refine le_of_eq_add (d := normSq e+two*d) ?_
  apply deriveNat
  simp only [Q.mk_add, Q.mk_mul, map_add, map_mul, normSq_eval, e, re_sub, im_sub] at h ⊢
  ipra_simps
  linear_combination -2*h

/-- If the center is bounded by A and the axial sum differs from four
centers by E, the averaged squared norm loses at most A*E/2.
A common squared scale R is retained throughout. -/
theorem center_energy (c r l u v A E R : PTm n)
    (hc : Γ ⊢[PRAAx] le (normSq c) (A*A*R))
    (he : Γ ⊢[PRAAx] le (normSq (sub (scale (num 4) c) (axialSum r l u v))) (E*E*R)) :
    Γ ⊢[PRAAx] le (num 4*normSq c) (axialEnergy r l u v+two*A*E*R) := by
  let p := scale (num 4) c
  let s := axialSum r l u v
  have inside := relative_dot p (sub p s) (num 4*A) E R
    (GaussianRelativeNormTriangle.relative_scale c A R (num 4) hc) he
  have paid := le_trans (squared_drop (Γ := Γ) p s)
    (add_le_add₂ (sum_energy r l u v) (mul_le_mul_left two inside))
  have cleared : Γ ⊢[PRAAx] le (num 4*(num 4*normSq c))
      (num 4*(axialEnergy r l u v+two*A*E*R)) :=
    le_congr ((normSq_scale _ _).eqTrans (by ipra_ring)) (by ipra_ring) paid
  exact Common.mul_cancel_le (Common.one_le_succ (num 3)) cleared

#print axioms center_energy

end LeanProofs.IPRA.Analysis.GaussianAxialEnergy
