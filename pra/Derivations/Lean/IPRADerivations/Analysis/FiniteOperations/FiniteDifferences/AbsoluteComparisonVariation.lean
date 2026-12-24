import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AbsoluteComparisonTest
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AbsoluteVariation
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.DifferenceTableArithmetic

/-! # Variation of a comparison of absolute values

Each of the four signed sums or differences has degree at most d.
Complement and conjunction therefore suffice for a bound of 4d.
Both inputs may vary along the line. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.SumTactics (inst2_one inst2_mul inst2_monus)
open NaturalMinimum (choose)

def towardBit (f g : ZT 2) := sign (f + -g) * sign (-f + -g)

def magnitudeBit (f g : ZT 2) :=
  monus one (monus one (towardBit f g) * monus one (towardBit f (-g)))

theorem magnitudeBit_at {Γ : List (Fm PTm 1)} (f g : ZT 2) (i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (magnitudeBit f g) i (var 0) ≐
      choose (zabs (entry f zero (pairT i (var 0)))) (zabs (entry g zero (pairT i (var 0)))) := by
  simp only [magnitudeBit,towardBit,inst2_monus,inst2_one,inst2_mul,sign_at,inst2_selector,
    entry_add,entry_neg]
  exact absTest_eq _ _

variable {M : PRAModel} {x : M.V} {f g : ZT 2} {d N : PTm 1}

theorem differences.toward (hf : differences M x f d N) (hg : differences M x g d N) :
    boundedIndicator M x (towardBit f g) N (d+d) :=
  (hf.add hg.neg).indicator.mul (hf.neg.add hg.neg).indicator

theorem differences.magnitude (hf : differences M x f d N) (hg : differences M x g d N) :
    boundedIndicator M x (magnitudeBit f g) N ((d+d)+(d+d)) :=
  ((hf.toward hg).complement.mul (hf.toward hg.neg).complement).complement

theorem differences.abs_le {p : PTm 2} (hf : differences M x f d N) (hg : differences M x g d N)
    (read : ∀ i, le i N ∈ theory M x → (inst2 p i (var 0) ≐
      choose (zabs (entry f zero (pairT i (var 0)))) (zabs (entry g zero (pairT i (var 0)))))
        ∈ theory M x) :
    boundedIndicator M x p N ((d+d)+(d+d)) := by
  refine (hf.magnitude hg).congr fun i hi => ?_
  ipra_derive [eq := read i hi]
  exact (magnitudeBit_at f g i).eqTrans eq.eqSymm

#print axioms magnitudeBit_at
#print axioms differences.toward
#print axioms differences.magnitude
#print axioms differences.abs_le

end LeanProofs.IPRA.Analysis.RowVariation
