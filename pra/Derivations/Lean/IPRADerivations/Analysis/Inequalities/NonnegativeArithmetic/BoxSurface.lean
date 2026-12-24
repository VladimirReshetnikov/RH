import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.LatticePowerDiscrepancy

/-! # Surface cost of a centered box at a norm threshold

At a positive threshold v, the upper radius
r+1, with r the floor of the d-th root, is at most 2r. The extra
position in the centered side costs at most one more copy of r. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (root positive bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c d v : PTm n}

def sideFactor (C : PTm n) := succ (two*(C*two))

def boxCost (d C K : PTm n) := d * (pw (sideFactor C) (pred d) * K)

theorem scaled_cutoff (v : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (c*v) (pw (c*succ (root v d)) d) := by
  have pc := le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp hc hd)
  exact le_congr (.eqRefl _) (pw_mul_bases _ _ _).eqSymm
    (Common.mul_le_mul pc (le_of_lt (bounds v hd).andE₂))

theorem box_side (C : PTm n) (hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (succ (two*(C*succ (root v d)))) (sideFactor C * root v d) := by
  have hr := positive hv hd
  have up : Γ ⊢[PRAAx] le (succ (root v d)) (two * root v d) :=
    le_congr (succ_eq_add_one _).eqSymm (by ipra_ring) (add_le_add_left _ hr)
  unfold sideFactor
  exact le_congr (succ_eq_add_one _).eqSymm (by ipra_ring)
    (Common.add_le_add (mul_le_mul_left two (mul_le_mul_left C up)) hr)

theorem box_surface {Γ : List (Fm PTm 1)} {d v : PTm 1} (C K : PTm 1)
    (hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (d * (pw (succ (two*(C*succ (root v d)))) (pred d) * K))
      (boxCost d C K * surface v d) := by
  have p := le_congr (.eqRefl _) (pw_mul_bases _ _ _) (pw_le_pw (pred d) (box_side C hv hd))
  unfold boxCost surface
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left d (mul_le_mul_right K p))

#print axioms scaled_cutoff
#print axioms box_side
#print axioms box_surface

end LeanProofs.IPRA.Analysis.LatticeCount
