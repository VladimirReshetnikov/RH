import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeHighest

/-! Read the reversal from rational arithmetic. A coefficient
comparison Pₘ₋ⱼ = −Cⱼ P₀ suffices, with no input valuations of the
normalized coefficients. Together with the conjugate table this
establishes the original index test for the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_neg)
open Primes (prime)
open RationalArithmetic (multiply represents subst_multiply subst_represents)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalNormalForm (denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalPrimeValuation (nonzero value subst_nonzero value_multiply value_of_representation)
open TerminalLatticeSpan (constantRelation originalPrice)
open TerminalNewtonEnvelope (estimates)
open TerminalNewtonFactors (Table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativeProduct (x y z : PTm n) :=
  represents z (-(numeratorOf (multiply x y))) (denominatorOf (multiply x y))

ipra_subst negativeProduct [subst_represents,subst_multiply,subst_numeratorOf,subst_denominatorOf]

def normalizedBy (P C m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  negativeProduct (entry (Syn.shift C) (var 0)) (entry (Syn.shift P) zero)
    (entry (Syn.shift P) (monus (Syn.shift m) (var 0))))

ipra_subst normalizedBy [Syn.subst_shift,Syn.shift_subst,subst_negativeProduct,subst_entry]

theorem negative_product (p x y z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x)
    (hy : Γ ⊢[PRAAx] nonzero y) (h : Γ ⊢[PRAAx] negativeProduct x y z) :
    Γ ⊢[PRAAx] nonzero z ⋏ ZT.eq (value p x+value p y) (value p z) := by
  have a := value_multiply p x y hp hx hy
  have b := zabs_neg (Γ := Γ) (numeratorOf (multiply x y))
  have c := value_of_representation p z _ _ hp (le_congr (.eqRefl _) b.eqSymm a.andE₁)
    (denominator_positive _) h
  have d : Γ ⊢[PRAAx] ZT.eq (value p z) (value p (multiply x y)) :=
    c.andE₂.eqTrans (congrAdd (ValuationMul.val_congr p b) (.eqRefl _))
  exact .andI c.andE₁ (ZT.derive ((ZT.toZ_eq a.andE₂).symm.trans (ZT.toZ_eq d).symm))

theorem reverse_values (P C p m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h0 : Γ ⊢[PRAAx] nonzero (entry P zero))
    (h : Γ ⊢[PRAAx] normalizedBy P C m) :
    Γ ⊢[PRAAx] reversed P C p m := by
  unfold reversed
  ipra_enter [hj] with [hp,h0,h] using [Fermat.subst_prime,subst_entry,subst_nonzero,subst_normalizedBy,subst_reversal]
  ipra_scope j sh Δ shifting [P,C,p,m]
  ipra_specialize h at j as s with [hj] using [normalizedBy,subst_negativeProduct,subst_entry]
  exact .impI (negative_product p' (entry C' j) (entry P' zero) (entry P' (monus m' j))
    hp.wk Prf.hyp0 h0.wk s.wk)

theorem original_of_factors (R : Table) (V : ZB) (F D P C p L m y t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (d : Γ ⊢[PRAAx] R.data V m y)
    (h : Γ ⊢[PRAAx] R.aligned P p L m y) (b : Γ ⊢[PRAAx] highest V L y t)
    (nrm : Γ ⊢[PRAAx] normalizedBy P C m)
    (rel : Γ ⊢[PRAAx] constantRelation (multiplicationMatrix F D m) C m) :
    Γ ⊢[PRAAx] originalPrice p F D m C t := by
  have e := R.envelope V P p L m y d h
  exact .andI rel (of_highest V P C p L m y t e b (reverse_values P C p m hp e.andE₂.andE₁.andE₁ nrm))

#print axioms negative_product
#print axioms reverse_values
#print axioms original_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSlope
