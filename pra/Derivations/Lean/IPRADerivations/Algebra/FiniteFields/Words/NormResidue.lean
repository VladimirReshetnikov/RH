import IPRADerivations.Algebra.FiniteFields.Words.NormIndex
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.GcdFiber

/-! # Equal norms of generator powers correspond to one residue class modulo p−1 -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H g a i j : PTm n}

theorem residue_of_power (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (e : Γ ⊢[PRAAx] power p d H a i ≐ power p d H a j) :
    Γ ⊢[PRAAx] rem i (order p d H a) ≐ rem j (order p d H a) := by
  have hi := rem_lt i _ (order_pos p d H a (Γ := Γ))
  have hj := rem_lt j _ (order_pos p d H a (Γ := Γ))
  have r := (reduce h ha i).eqSymm.eqTrans (e.eqTrans (reduce h ha j))
  ipra_cases (lt_or_le (rem i (order p d H a)) (rem j (order p d H a)))
    as [ltij,ji] with [h,ha,r,hi,hj]
  · exact .botE _ ((distinct h ha ltij hj).impE r)
  ipra_cases (lt_or_le (rem j (order p d H a)) (rem i (order p d H a)))
    as [ltji,ij] with [h,ha,r,hi,ji]
  · exact .botE _ ((distinct h ha ltji hi).impE r.eqSymm)
  exact le_antisymm ij ji

theorem power_test (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) (i j : PTm n) :
    Γ ⊢[PRAAx] eqb (power p d H a i) (power p d H a j) ≐
      eqb (rem i (order p d H a)) (rem j (order p d H a)) := by
  refine GcdFiber.eqb_iff (.impI (residue_of_power h.wk ha.wk .hyp0)) ?_
  ipra_enter [e] with [h,ha]
  refine (reduce h ha _).eqTrans (Prf.eqTrans ?_ (reduce h ha _).eqSymm)
  ipra_rw [e] using [subst_power]

theorem norm_power_test (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (i j : PTm n) :
    Γ ⊢[PRAAx] eqb (fieldNorm p d H (power p d H g i)) (fieldNorm p d H (power p d H g j)) ≐
      eqb (rem i (monus p one)) (rem j (monus p one)) := by
  have z := norm_generator_order h hg
  refine (Common.congrEqb (norm_power h hg.andE₁.andE₁ i) (norm_power h hg.andE₁.andE₁ j)).eqTrans ?_
  exact (power_test h (power_mem h hg.andE₁ (normIndex p d)) i j).eqTrans
    (Common.congrEqb (congrAp2 remF (.eqRefl _) z) (congrAp2 remF (.eqRefl _) z))

#print axioms power_test
#print axioms norm_power_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
