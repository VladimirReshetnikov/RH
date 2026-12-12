import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRestriction

/-! An integer comparison suffices to pay the restricted energy.
The numerator includes the squared cardinality, each stage's
residual factor, the branching factor and a final residual factor.
All factors use the declared denominators before normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open RationalAlgebra (positive_product)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (order_of_representations)
open RationalConvexSecants (scale multiply_natural_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open TerminalGramProducer (ratio)
open TerminalLiftProduct (upper lower)
open TerminalLiftResidual (norm)
open TerminalLiftTuple (count)
open private product from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedTriangle

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def numerator (I x m P : PTm n) :=
  PTm.num 4*(P*((count s.radix x m*count s.radix x m)*upper s.num I m x))

def divisor (D x m Q : PTm n) := Q*lower s.den D m x

def price (I D x m P Q A E : PTm n) :=
  le (s.numerator I x m P*E) (A*s.divisor D x m Q)

ipra_subst numerator
ipra_subst divisor
ipra_subst price

theorem paid (I D x m P Q A E : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (he : Γ ⊢[PRAAx] le one E)
    (hd : Γ ⊢[PRAAx] le one (lower s.den D m x))
    (h : Γ ⊢[PRAAx] s.price I D x m P Q A E) :
    Γ ⊢[PRAAx] rationalLE (scale (PTm.num 4) (s.bound I D x m P Q)) (ratio A E) := by
  have v := normalize_preserves_value (ZT.ofNat (upper s.num I m x)) _ hd
  have a := multiply_natural_representation (count s.radix x m*count s.radix x m) _ _ _ v
  have r := multiply_natural_representation (PTm.num 4) _ _ _
    (product (normalize_preserves_value (ZT.ofNat P) _ hq) a)
  refine order_of_representations _ _ _ _ _ _ r (normalize_preserves_value (ZT.ofNat A) _ he)
    (positive_product hq hd) he ?_
  unfold price numerator divisor at h
  ipra_zle sl h

theorem response (I D x m B b P Q c d V j A E : PTm n)
    (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] s.test I D x m B b P Q c d V j)
    (hp : Γ ⊢[PRAAx] s.price I D x m P Q A E) :
    Γ ⊢[PRAAx] rationalLE (norm V b j) (ratio A E) :=
  transitive (s.observed _ _ _ _ _ _ _ _ _ _ _ _ h)
    (s.paid _ _ _ _ _ _ _ _ h.andE₂.andE₁ he (s.denominator I D x m h.andE₁) hp)

#print axioms paid
#print axioms response

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
