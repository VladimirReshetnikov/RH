import IPRADerivations.Foundations.BlockCoordinates
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPointPair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitComplement

/-! Decode equality of two digit positions into equality of their
places, rows and columns. The indicator version supplies the
three factors used by the point trace calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Foundations.BlockCoordinates (unpack_label address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem position_unique (N t r c l i j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] position N t r c ≐ position N l i j) :
    Γ ⊢[PRAAx] t ≐ l ⋏ r ≐ i ⋏ c ≐ j := by
  ipra_rcases unpack_label hc hj h as ⟨e,ej⟩
  ipra_rcases unpack_label hr hi e as ⟨el,ei⟩
  exact .andI el (.andI ei ej)

theorem last_bit (N a b i j x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] eqb (a*N+i) (b*N+j)*x ≐ eqb i j*(eqb a b*x) :=
  (congrMul (address a b N i j hi hj) (.eqRefl x)).eqTrans
    ((congrMul (mul_comm _ _) (.eqRefl x)).eqTrans (mul_assoc _ _ _))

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
