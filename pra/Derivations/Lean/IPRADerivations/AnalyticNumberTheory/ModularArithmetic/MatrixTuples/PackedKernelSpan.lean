import IPRADerivations.Algebra.FiniteFields.Words.CompanionOne
import IPRADerivations.Algebra.FiniteFields.Words.CompanionExtension
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedNullity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalProduct

/-! # A maximal frame spans every vector of the kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteFields (linear_one companion_one companion_alternatives)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d k A V X R l : PTm n}

theorem kernelFrame_extend (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] kernelFrame p m d k A V)
    (hx : Γ ⊢[PRAAx] lt X (size p d one)) (e : Γ ⊢[PRAAx] mul p m d one A X ≐ zero)
    (rv : Γ ⊢[PRAAx] mul p one d k R V ≐ zero) (rx : Γ ⊢[PRAAx] mul p one d one R X ≐ unit p one) :
    Γ ⊢[PRAAx] hasKernelFrame p m d (succ k) A ≐ one := by
  have a := succ_eq_add_one (Γ := Γ) k
  have g := horizontal_frame hp a h.andE₁ hx h.andE₂.andE₁ rx rv
  exact hasKernelFrame_of (.andI (horizontal_lt a h.andE₁ hx) (.andI g
    ((mul_horizontal _ _ hp a h.andE₁ hx).eqTrans ((horizontal_eq _ _ _ h.andE₂.andE₂ e).eqTrans
      (horizontal_zero _ _ _)))))

theorem maximalKernel_spans (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] maximalKernel p m d k A V)
    (hx : Γ ⊢[PRAAx] lt X (size p d one)) (e : Γ ⊢[PRAAx] mul p m d one A X ≐ zero) :
    Γ ⊢[PRAAx] mul p d k one V (mul p k d one (frameInverse p d k V) X) ≐ X := by
  have p₀ := le_congr (.eqRefl one) (GRH.test_of_prime hp).eqSymm (le_refl one)
  have a := h.andE₁
  have g := (frameInverse_spec a.andE₂.andE₁).andE₂
  have v := (unit_mul hp.andE₁ a.andE₁).eqTrans (mul_unit hp.andE₁ a.andE₁).eqSymm
  have x := (unit_mul hp.andE₁ hx).eqTrans ((mul_unit hp.andE₁ hx).eqSymm.eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) (companion_one p₀).eqSymm))
  ipra_cases (companion_alternatives (linear_one p₀) a.andE₁ hx g v x)
    as [inside,outside] with [hp,h,hx,e]
  · exact inside.andE₁
  exact one_ne_zero _ ((kernelFrame_extend hp.andE₁ h.andE₁ hx e outside.andE₁ outside.andE₂).eqSymm.eqTrans h.andE₂)

theorem maximalKernel_killed (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] maximalKernel p m d k A V)
    (hx : Γ ⊢[PRAAx] lt X (size p d one)) (e : Γ ⊢[PRAAx] mul p m d one A X ≐ zero)
    (r : Γ ⊢[PRAAx] mul p l d k R V ≐ zero) :
    Γ ⊢[PRAAx] mul p l d one R X ≐ zero := by
  have f := le_trans Common.one_le_two hp.andE₁
  exact (mul_eq _ _ _ _ (.eqRefl _) (maximalKernel_spans hp h hx e).eqSymm).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ f).eqSymm.eqTrans
      ((mul_eq _ _ _ _ r (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ f)))

#print axioms maximalKernel_spans
#print axioms maximalKernel_killed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
