import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocatedRows

/-! # A bit deciding which pairs of labels contribute

The product of the equality bit and the second label is nonzero
exactly for a common nonzero label. The mixed case is its complement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {mixed : Bool} {a j : PTm n}

def requiredBit (mixed : Bool) (a j : PTm n) :=
  let other := eqb (eqb a j * j) zero
  if mixed then other else monus one other

theorem subst_requiredBit {r : ℕ} (σ : Fin n → PTm r) (mixed : Bool) (a j : PTm n) :
    Syn.subst σ (requiredBit mixed a j) = requiredBit mixed (Syn.subst σ a) (Syn.subst σ j) := by
  cases mixed <;> simp [requiredBit]

theorem requiredBit_cases (mixed : Bool) (a j : PTm n) :
    Γ ⊢[PRAAx] requiredBit mixed a j ≐ zero ⋎ requiredBit mixed a j ≐ one := by
  cases mixed
  · exact .orE (eq_or_ne (eqb a j * j) zero)
      (.orI₁ (Common.eqb_compl_zero_of_eq Prf.hyp0)) (.orI₂ (Common.eqb_compl_one_of_ne Prf.hyp0))
  exact Common.eqb_zero_or_one _ _

private theorem common_ne (eq : Γ ⊢[PRAAx] a ≐ j) (nz : Γ ⊢[PRAAx] neg (j ≐ zero)) :
    Γ ⊢[PRAAx] neg (eqb a j * j ≐ zero) :=
  Order.ne_zero_congr ((congrMul (eqb_of_eq eq) (.eqRefl _)).eqTrans (one_mul j)).eqSymm nz

theorem requiredBit_of (h : Γ ⊢[PRAAx] required mixed a j) :
    Γ ⊢[PRAAx] requiredBit mixed a j ≐ one := by
  cases mixed
  · exact Common.eqb_compl_one_of_ne (common_ne h.andE₁ h.andE₂)
  exact eqb_of_eq (.orE h (mul_eq_zero_of_right Prf.hyp0) (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)))

theorem of_requiredBit (h : Γ ⊢[PRAAx] neg (requiredBit mixed a j ≐ zero)) :
    Γ ⊢[PRAAx] required mixed a j := by
  cases mixed
  · have nz : Γ ⊢[PRAAx] neg (eqb a j * j ≐ zero) :=
      .impI (h.wk.impE (Common.eqb_compl_zero_of_eq Prf.hyp0))
    have parts := Order.factors_ne_zero nz
    exact .andI (.orE (eq_or_ne a j) Prf.hyp0
      (.botE _ (parts.andE₁.wk.impE (eqb_of_ne Prf.hyp0)))) parts.andE₂
  ipra_rcases eq_or_ne j zero as zero | nz with [h]
  · exact .orI₁ zero
  ipra_rcases eq_or_ne a j as eq | ne with [h,nz]
  · exact .botE _ (h.impE (eqb_of_ne (common_ne eq nz)))
  exact .orI₂ ne

#print axioms requiredBit_cases
#print axioms requiredBit_of
#print axioms of_requiredBit

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
