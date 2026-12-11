import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistOddPartSquare

/-! A deterministic square test for the original odd part of a pair. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartSquareTest

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartSquare (oddPart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairRoot (a b : PTm n) : PTm n := isqrt (oddPart (a*b))

def squarePairBit (a b : PTm n) : PTm n :=
  eqb (oddPart (a*b)) (pairRoot a b*pairRoot a b)

/-- An exact witness is read back by the original bounded root search. -/
theorem root_readback (a b t : PTm n) (h : Γ ⊢[PRAAx] oddPart (a*b) ≐ t*t) :
    Γ ⊢[PRAAx] pairRoot a b ≐ t := by
  have next := succ_eq_add_one (Γ := Γ) t
  have higher : Γ ⊢[PRAAx] lt (t*t) ((t+one)*(t+one)) :=
    le_congr (.eqRefl _) (congrMul next next) (Common.sq_lt_sq (Order.lt_succ_of_le (le_refl t)))
  exact isqrt_unique (le_congr (.eqRefl _) h.eqSymm (le_refl _)) (le_congr (congrSucc h.eqSymm) (.eqRefl _) higher)

theorem accepted_pair (a b : PTm n) (h : Γ ⊢[PRAAx] squarePairBit a b ≐ one) :
    Γ ⊢[PRAAx] oddPart (a*b) ≐ pairRoot a b*pairRoot a b :=
  Common.eq_of_eqb h

theorem accepts_square (a b t : PTm n) (h : Γ ⊢[PRAAx] oddPart (a*b) ≐ t*t) :
    Γ ⊢[PRAAx] squarePairBit a b ≐ one := by
  have root := root_readback a b t h
  exact eqb_of_eq (h.eqTrans (congrMul root.eqSymm root.eqSymm))

#print axioms root_readback
#print axioms accepted_pair
#print axioms accepts_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartSquareTest
