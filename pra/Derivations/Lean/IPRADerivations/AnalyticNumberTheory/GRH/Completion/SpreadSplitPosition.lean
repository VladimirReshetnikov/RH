import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPointPair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitComplement

/-! Decode equality of two digit positions into equality of their
places, rows and columns. The indicator version supplies the
three factors used by the point trace calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unpack_last (N a b i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] a*N+i ≐ b*N+j) :
    Γ ⊢[PRAAx] a ≐ b ⋏ i ≐ j := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have x := BlockSum.qr_block (i := a) pos hi
  have y := BlockSum.qr_block (i := b) pos hj
  exact .andI (x.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans y.andE₁))
    (x.andE₂.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans y.andE₂))

theorem position_unique (N t r c l i j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] position N t r c ≐ position N l i j) :
    Γ ⊢[PRAAx] t ≐ l ⋏ r ≐ i ⋏ c ≐ j := by
  ipra_rcases unpack_last _ _ _ _ _ hc hj h as ⟨e,ej⟩
  ipra_rcases unpack_last _ _ _ _ _ hr hi e as ⟨el,ei⟩
  exact .andI el (.andI ei ej)

theorem last_bit (N a b i j x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] eqb (a*N+i) (b*N+j)*x ≐ eqb i j*(eqb a b*x) := by
  ipra_cases (eq_or_ne (a*N+i) (b*N+j)) as [hit,miss] with [hi,hj]
  · ipra_rcases unpack_last _ _ _ _ _ hi hj hit as ⟨above,last⟩
    ipra_rw [eqb_of_eq hit,eqb_of_eq last,eqb_of_eq above,one_mul,one_mul]
  · ipra_rw [eqb_of_ne miss,zero_mul]
    ipra_cases (eq_or_ne i j) as [same,off] with [miss]
    · have ne : _ ⊢[PRAAx] neg (a ≐ b) :=
        .impI (miss.wk.impE (congrAdd (congrMul .hyp0 (.eqRefl _)) same.wk))
      exact (mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne ne))).eqSymm
    · exact (mul_eq_zero_of_left (eqb_of_ne off)).eqSymm

theorem position_bit (N t r c l i j x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] eqb (position N t r c) (position N l i j)*x ≐
      eqb c j*(eqb r i*(eqb t l*x)) :=
  (last_bit N (t*N+r) (l*N+i) c j x hc hj).eqTrans
    (congrMul (.eqRefl _) (last_bit N t l r i x hr hi))

#print axioms position_unique
#print axioms position_bit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
