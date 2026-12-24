import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.NaturalPowerIncrement
import IPRADerivations.Foundations.IntegerRoot

/-! # A mesh for comparing counts at two scales

Bracket q^d c by p^d and (p+1)^d. The choice of q makes the
width of this interval, multiplied by W, strictly smaller than q^d.
All three grid sizes are terms of primitive recursive arithmetic. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (root bounds)
open LeanProofs.IPRA.PowerTactics (pt_le_of_pw_le_pw pt_le_base_pw)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d q p : PTm n}

def mesh (d c W : PTm n) := succ (d * pw (succ c) (pred d) * W)
def lowerScale (q d c : PTm n) := root (pw q d * c) d

theorem scale_bound (c : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hq : Γ ⊢[PRAAx] le one q) (lo : Γ ⊢[PRAAx] le (pw p d) (pw q d * c)) :
    Γ ⊢[PRAAx] le (succ p) (q * succ c) := by
  have cap : Γ ⊢[PRAAx] le p (q*c) :=
    pt_le_of_pw_le_pw hd (le_trans lo (le_congr (.eqRefl _) (pw_mul_bases q c d).eqSymm
      (mul_le_mul_left _ (pt_le_base_pw hd))))
  ipra_le sl cap + sl hq

theorem fine_mesh (c W : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let q := mesh d c W
    let p := lowerScale q d c
    Γ ⊢[PRAAx] lt (d * pw (succ p) (pred d) * W) (pw q d) := by
  intro q p
  have hq : Γ ⊢[PRAAx] le one q := Common.one_le_succ _
  have lo : Γ ⊢[PRAAx] le (pw p d) (pw q d * c) := (bounds _ hd).andE₁
  have top := le_congr (.eqRefl _) (pw_mul_bases q (succ c) (pred d))
    (pw_le_pw (pred d) (scale_bound c hd hq lo))
  have step : Γ ⊢[PRAAx] lt (d * pw (succ c) (pred d) * W) q := le_refl _
  have split : Γ ⊢[PRAAx] pw q d ≐ pw q (pred d) * q :=
    (congrAp2 powF (Common.pos_of_one_le hd) (.eqRefl _)).eqTrans (pw_succ _ _)
  refine lt_of_le_of_lt ?_ (lt_congr (.eqRefl _) split.eqSymm
    (Order.mul_lt_mul_left (pw_one_le hq (pred d)) step))
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right W (mul_le_mul_left d top))

#print axioms scale_bound
#print axioms fine_mesh

end LeanProofs.IPRA.Analysis.LatticeCount
