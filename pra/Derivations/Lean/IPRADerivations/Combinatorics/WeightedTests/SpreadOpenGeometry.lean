import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenColumns
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenWeights

/-! # Compute the full pairing constant at a rational place

Use the maximal frame radius and the actual product of squared scales.
The degree times the open-cell constant has rational lower bound G/H.
The formulas use no cancellation of the denominators of the individual
columns. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b N M D ρ k G : PTm n}

def radius (b t : PTm n) := pw b (num 37*t)

def costNum (H d b T t k : PTm n) :=
  H*pw d two*pw (pw (radius b t) (num 9*t)*pw T two) (extra t)*pw (two*pw T two) (pred k)

def costDen (G S t k : PTm n) :=
  G*pw (pw S two) (extra t)*pw (pw S two) (pred k)

ipra_subst radius
ipra_subst costNum [subst_radius,subst_extra]
ipra_subst costDen [subst_extra]

theorem cost_positive (k : PTm n) (ρ : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (dm : Γ ⊢[PRAAx] le D M)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G) :
    let x := columnData ρ M D N
    let t := succ ρ
    Γ ⊢[PRAAx] le one (costDen G (ap2 (prodF columnNum) t x) t k) ⋏
      le one (weightedProduct columnNum columnShift x k t) := by
  intro x t
  have hs := pw_one_le (columns_positive ρ hd dm hn).andE₁ two
  refine .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _ hg (pw_one_le hs _))
    (pw_one_le hs _)) ?_
  unfold weightedProduct x
  ipra_prod_pos [_hi] with [hd,dm] using [subst_columnData]
  ipra_rw [weightedColumn_at,columnNum_at]
  exact pw_one_le (pw_one_le (le_trans hd dm) _) _

theorem rational_place (G H d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k)
    (hd : Γ ⊢[PRAAx] le one D) (dm : Γ ⊢[PRAAx] le D M)
    (hm : Γ ⊢[PRAAx] le M (D*pw b (num 23)))
    (hn : Γ ⊢[PRAAx] le one N) (cap : Γ ⊢[PRAAx] le N (pw b (num 60*succ ρ))) :
    let x := columnData ρ M D N
    let t := succ ρ
    let S := ap2 (prodF columnNum) t x
    let T := ap2 (prodF columnDen) t x
    let L := weightedProduct columnNum columnShift x k t
    let K := weightedProduct columnDen columnShift x k t
    Γ ⊢[PRAAx] le (costNum H d b T t k*G*pw L two)
      (costDen G S t k*H*pw d two*pw K two*(pw two k*pw b (lossAt t))) := by
  intro x t S T L K
  have hs := columns_positive ρ hd dm hn
  have cmp := rational_factors k hb dm hm hn cap
  refine open_place hs.andE₁ hs.andE₂ hk cmp.andE₁ cmp.andE₂.andE₁ cmp.andE₂.andE₂
    (le_refl (radius b t)) ?_
  unfold costNum costDen
  ipra_le!

#print axioms cost_positive
#print axioms rational_place

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
