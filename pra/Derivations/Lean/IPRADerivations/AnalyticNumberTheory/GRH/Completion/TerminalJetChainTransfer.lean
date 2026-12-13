import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainKernel

/-! Finite multivariate linear substitution on a prescribed pair of
monomial lists. For a direction matrix M, the row transformation uses
the factorials of source exponents. The transpose transformation uses
the factorials of the direction exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open RationalIntegerNormalization (normalize subst_normalize)
open TerminalJetDivisibility (factorialTerms factorial_terms_at multiFact)
open TerminalJetExponential (rationalJet)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (A B : PTm 2) (a b M v : PTm 1)

/-- A and B list the exponents in the direction and source variables,
respectively. The direction matrix has a rows and b columns. -/
def transfer : PTm 3 :=
  kernel (inst1 M (var 2)) (inst2 A (var 0) (var 2)) (inst2 B (var 1) (var 2))
    (inst1 a (var 2)) (inst1 b (var 2)) (inst1 v (var 2))

theorem transfer_at (i j y : PTm n) :
    inst3 (transfer A B a b M v) i j y =
      kernel (inst1 M y) (inst2 A i y) (inst2 B j y) (inst1 a y) (inst1 b y) (inst1 v y) := by
  simp only [transfer,inst3,subst_kernel,subst_inst1,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

variable (F : PTm 2) (V : ZB) (N J : PTm 1)

def source : PTm 2 := multiply (normalize (ZT.ofNat (factorialTerms B b)) one) F

theorem source_at (j y : PTm n) :
    inst2 (source B b F) j y =
      multiply (normalize (ZT.ofNat (multiFact (inst2 B j y) (inst1 b y))) one) (inst2 F j y) := by
  unfold source
  rw [multiply_at,← factorial_terms_at]
  simp only [inst2,subst_normalize,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]

def polynomial := weighted (factorialTerms A a) V

theorem polynomial_at (i y : PTm n) :
    inst2 (polynomial A a V) i y =
      normalize (ZT.ofNat (multiFact (inst2 A i y) (inst1 a y))*V.val i y) one := by
  rw [← factorial_terms_at]
  unfold polynomial weighted inst2
  rw [subst_normalize,ZT.subst_mul,ZT.subst_ofNat]
  simp only [one,PTm.subst_succ,PTm.subst_zero]
  rfl

def pullback : PTm 2 :=
  row (second (source B b F) (transfer A B a b M v)) (var 0) (inst1 J (var 1)) (var 1)

def transpose : PTm 2 :=
  column (first (polynomial A a V) (transfer A B a b M v)) (var 0) (inst1 N (var 1)) (var 1)

theorem pullback_at (i y : PTm n) :
    inst2 (pullback A B a b M v F J) i y =
      row (second (source B b F) (transfer A B a b M v)) i (inst1 J y) y := by
  simp only [pullback,inst2,subst_row,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem transpose_at (j y : PTm n) :
    inst2 (transpose A B a b M v V N) j y =
      column (first (polynomial A a V) (transfer A B a b M v)) j (inst1 N y) y := by
  simp only [transpose,inst2,subst_column,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem chain (y : PTm n) :
    Γ ⊢[PRAAx] rationalJet (factorialTerms A a) (pullback A B a b M v F J) V (inst1 N y) y ≐
      pairing (transpose A B a b M v V N) (source B b F) (inst1 J y) y := by
  refine adjoint (polynomial A a V) (source B b F) (transfer A B a b M v) _ _ _ _ _ ?_ ?_
  · unfold pulls
    ipra_enter [_hi] using [subst_inst1]
    rw [pullback_at]
    exact .eqRefl _
  · unfold pushes
    ipra_enter [_hj] using [subst_inst1]
    rw [transpose_at]
    exact .eqRefl _

#print axioms transfer_at
#print axioms source_at
#print axioms polynomial_at
#print axioms pullback_at
#print axioms transpose_at
#print axioms chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
