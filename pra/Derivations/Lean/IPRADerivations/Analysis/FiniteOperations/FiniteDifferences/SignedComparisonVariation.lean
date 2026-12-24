import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AbsoluteVariation
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.DifferenceTableArithmetic

/-! # Order and equality tests on two signed rows

The order bit is one nonpositivity test. Equality is the conjunction
of the two orders, so its variation costs at most twice the degree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (selector)
open NaturalMinimum (choose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem both_orders (a b : PTm n) :
    Γ ⊢[PRAAx] choose a b * choose b a ≐ eqb a b := by
  unfold choose
  ipra_rcases eq_or_ne a b as e | e
  · ipra_rw* [e,monus_self,eqb_of_eq (.eqRefl _),one_mul]
  · ipra_rcases le_total a b as h | h with [e]
    · have ne : _ ⊢[PRAAx] neg (monus b a ≐ zero) :=
        .impI (.impE e.wk (le_antisymm h.wk Prf.hyp0))
      ipra_rw [eqb_of_ne ne,eqb_of_ne e,mul_zero]
    · have ne : _ ⊢[PRAAx] neg (monus a b ≐ zero) :=
        .impI (.impE e.wk (le_antisymm Prf.hyp0 h.wk))
      ipra_rw [eqb_of_ne ne,eqb_of_ne e,zero_mul]

def leBit (u v : ZT n) := choose (u.pos + v.neg) (v.pos + u.neg)
def eqBit (u v : ZT n) := eqb (u.pos + v.neg) (v.pos + u.neg)

theorem selector_le (u v : ZT n) :
    Γ ⊢[PRAAx] selector (u + -v) ≐ leBit u v :=
  Common.congrEqb (congrMonus (.eqRefl _) (add_comm u.neg v.pos)) (.eqRefl _)

theorem selector_eq (u v : ZT n) :
    Γ ⊢[PRAAx] selector (u + -v) * selector (v + -u) ≐ eqBit u v :=
  (congrMul (selector_le u v) (selector_le v u)).eqTrans (both_orders _ _)

variable {M : PRAModel} {x : M.V} {f g : ZT 2} {d N : PTm 1} {p : PTm 2}

theorem differences.le_bit (hf : differences M x f d N) (hg : differences M x g d N)
    (read : ∀ i, le i N ∈ theory M x → (inst2 p i (var 0) ≐
      leBit (entry f zero (pairT i (var 0))) (entry g zero (pairT i (var 0)))) ∈ theory M x) :
    boundedIndicator M x p N d := by
  refine (hf.add hg.neg).indicator.congr fun i hi => ?_
  simp only [sign_at,inst2_selector,entry_add,entry_neg]
  ipra_derive [eq := read i hi]
  exact (selector_le _ _).eqTrans eq.eqSymm

theorem differences.eq_bit (hf : differences M x f d N) (hg : differences M x g d N)
    (read : ∀ i, le i N ∈ theory M x → (inst2 p i (var 0) ≐
      eqBit (entry f zero (pairT i (var 0))) (entry g zero (pairT i (var 0)))) ∈ theory M x) :
    boundedIndicator M x p N (d+d) := by
  refine ((hf.add hg.neg).indicator.mul (hg.add hf.neg).indicator).congr fun i hi => ?_
  simp only [SumTactics.inst2_mul,sign_at,inst2_selector,entry_add,entry_neg]
  ipra_derive [eq := read i hi]
  exact (selector_eq _ _).eqTrans eq.eqSymm

#print axioms selector_le
#print axioms selector_eq
#print axioms differences.le_bit
#print axioms differences.eq_bit

end LeanProofs.IPRA.Analysis.RowVariation
