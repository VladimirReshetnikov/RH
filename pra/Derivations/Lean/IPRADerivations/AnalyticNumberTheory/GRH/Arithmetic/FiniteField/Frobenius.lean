import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Fermat

/-! Write conjugates as powers of a fixed element.
The Frobenius shifts of g^a have exponents a p^j modulo
p^d − 1, even before a generator has been chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generator (p d H g : PTm n) := member p d g ⋏ order p d H g ≐ size p d
def conjugate (p d H x j : PTm n) := power p d H x (pw p j)
ipra_subst generator
ipra_subst conjugate [subst_power]

variable {p d H g a b : PTm n}

theorem size_pos (h : Γ ⊢[PRAAx] valid p d H) : Γ ⊢[PRAAx] le one (size p d) :=
  Common.one_le_monus_of_lt _ _ (identity h).andE₁

theorem reduce_size (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] member p d g) (a : PTm n) :
    Γ ⊢[PRAAx] power p d H g a ≐ power p d H g (rem a (size p d)) := by
  have e := (div_mod_at (x := a) (Common.pos_of_one_le (size_pos h))).andE₁
  have r := power_add h hg.andE₁ (size p d*quo a (size p d)) (rem a (size p d))
  ipra_rw [e.eqSymm,power_mul h hg.andE₁,fermat h hg,one_power h] at r using [subst_power,subst_mul]
  exact r.eqTrans (left_one h (power_lt h _ _))

theorem frobenius (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] member p d g) (a j : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (power p d H g a) j ≐ power p d H g (rem (a*pw p j) (size p d)) :=
  (power_mul h hg.andE₁ _ _).eqSymm.eqTrans (reduce_size h hg _)

theorem injective (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (ha : Γ ⊢[PRAAx] lt a (size p d)) (hb : Γ ⊢[PRAAx] lt b (size p d))
    (e : Γ ⊢[PRAAx] power p d H g a ≐ power p d H g b) : Γ ⊢[PRAAx] a ≐ b := by
  have hi := lt_congr (.eqRefl _) hg.andE₂.eqSymm ha
  have hj := lt_congr (.eqRefl _) hg.andE₂.eqSymm hb
  ipra_cases (lt_or_le a b) as [ltab,ba] with [h,hg,e,hi,hj]
  · exact .botE _ ((distinct h hg.andE₁ ltab hj).impE e)
  ipra_cases (lt_or_le b a) as [ltba,ab] with [h,hg,e,hi,ba]
  · exact .botE _ ((distinct h hg.andE₁ ltba hi).impE e.eqSymm)
  · exact le_antisymm ab ba

theorem read_exponent (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (a j : PTm n) (hb : Γ ⊢[PRAAx] lt b (size p d))
    (e : Γ ⊢[PRAAx] power p d H g b ≐ conjugate p d H (power p d H g a) j) :
    Γ ⊢[PRAAx] rem (a*pw p j) (size p d) ≐ b :=
  injective h hg (div_mod_at (Common.pos_of_one_le (size_pos h))).andE₂ hb
    (e.eqTrans (frobenius h hg.andE₁ a j)).eqSymm

#print axioms frobenius
#print axioms injective
#print axioms read_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
