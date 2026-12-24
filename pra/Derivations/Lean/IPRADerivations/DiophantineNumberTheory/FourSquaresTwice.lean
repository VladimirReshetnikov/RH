import IPRADerivations.DiophantineNumberTheory.FourSquares

/-! # Four computed squares summing to the predecessor of twice a positive number -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.DiophantineNumberTheory.FourSquares

open_ipra
open FourSquaresAlgebra (N4)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm n}

@[simp] theorem subst_Wf {l : ℕ} (σ : Fin n → PTm l) (m : PTm n) (i : Fin 4) :
    Syn.subst σ (Wf m i) = Wf (Syn.subst σ m) i := by
  fin_cases i <;> simp [Wf,bd]

def oddWitness (c : PTm n) (i : Fin 4) := Wf (pred (two*c)) i

@[simp] theorem subst_oddWitness {l : ℕ} (σ : Fin n → PTm l) (c : PTm n) (i : Fin 4) :
    Syn.subst σ (oddWitness c i) = oddWitness (Syn.subst σ c) i := by
  simp [oddWitness]

theorem odd_four_squares (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] N4 (oddWitness c 0) (oddWitness c 1) (oddWitness c 2) (oddWitness c 3) + one ≐ two*c :=
  (congrAdd (four_squares (pred (two*c))) (.eqRefl one)).eqTrans
    ((succ_eq_add_one _).eqSymm.eqTrans (Common.pos_of_one_le (Common.one_le_two_mul c hc)).eqSymm)

#print axioms odd_four_squares

end LeanProofs.IPRA.DiophantineNumberTheory.FourSquares
