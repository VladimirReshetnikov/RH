import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitField

/-! The defining word presents a field in which the distinguished
class of X generates all nonzero words. This intrinsic property
does not refer to any auxiliary choice of generator or field. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports
open Annihilator (point subst_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primitive (p d w : PTm n) := valid p d w ⋏ generator p d w (point p d w)
ipra_subst primitive [subst_valid,subst_generator,subst_point]

variable {p d H w x : PTm n}

theorem unit (h : Γ ⊢[PRAAx] realization p d H w x) :
    Γ ⊢[PRAAx] member p d (point p d w) := by
  have t := regular h one
  unfold residue at t
  ipra_rw [at_one (field h) (root_lt h.andE₁ h.andE₂.andE₁)] at t using [subst_member]
  exact t

theorem full (h : Γ ⊢[PRAAx] realization p d H w x) :
    Γ ⊢[PRAAx] primitive p d w := by
  let a := point p d w
  let k := order p d w a
  have f := field h
  have u := unit h
  have t : Γ ⊢[PRAAx] residue p d w k ≐ residue p d w zero :=
    (cycle f u).andE₂.eqTrans (initial _ _ _ _).eqSymm
  refine .andI f (.andI u (le_antisymm (minimal _ _ _ _ _ (size_pos f) (fermat f u)) ?_))
  ipra_cases (lt_or_le k (size p d)) as [low,ok] with [h,f,t]
  · have z := distinct h low (size_pos f) t
    exact .botE _ ((Common.ne_of_lt (order_pos _ _ _ _)).impE z.eqSymm)
  · exact ok

theorem of_unit_root {g a : PTm n} (h : Γ ⊢[PRAAx] valid p d H)
    (hg : Γ ⊢[PRAAx] generator p d H g) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (ha : Γ ⊢[PRAAx] gcd a (size p d) ≐ one)
    (root : Γ ⊢[PRAAx] atPower p d H g w a ≐ zero) :
    Γ ⊢[PRAAx] primitive p d w :=
  full (.andI h (.andI hw (.andI (unit_power h hg ha) root)))

#print axioms full
#print axioms of_unit_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
