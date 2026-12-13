import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainSupport

/-! It suffices to compare coefficients of one degree on each side of
the substitution. The other coefficients of the input series are free. -/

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
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalFiniteFubini (rowFirst row_sum_at)
open TerminalJetExponential (multiply_zero_left multiply_zero_right rationalJet directionIdentity)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (homogeneous factorialTerms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (A B : PTm 2) (a b M v : PTm 1) (V : ZB) (F P Q : PTm 2)

private theorem subst_zval {l : ℕ} (σ : Fin n → PTm l) (W : ZB) (i y : PTm n) :
    (W.val i y).subst σ = W.val (Syn.subst σ i) (Syn.subst σ y) := by
  simp only [ZT.subst,ZB.val,subst_inst2]

def grade (i y : PTm n) := totalDegree (inst2 A i y) (inst1 a y)
ipra_subst grade [totalDegree]

private theorem shift1 (a : PTm 1) (y : PTm n) :
    Syn.shift (inst1 a y) = inst1 a (Syn.shift y) := by
  simp only [Syn.shift,subst_inst1]

def singleDegree (d N y : PTm n) := homogeneous A V a d N y
ipra_subst singleDegree [homogeneous,totalDegree,shift1,subst_zval,Syn.subst_shift,Syn.shift_subst]

def compareSeries (d N J y : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  grade A a (var 0) (Syn.shift y) ≐ Syn.shift d ⟶
  inst2 P (var 0) (Syn.shift y) ≐
    row (second (source B b F) (transfer A B a b M v)) (var 0) (Syn.shift J) (Syn.shift y))

def comparePolynomial (d N J y c : PTm n) := Fm.all (lt (var 0) (Syn.shift J) ⟶
  grade B b (var 0) (Syn.shift y) ≐ Syn.shift d ⟶
  column (first (polynomial A a V) (transfer A B a b M v)) (var 0) (Syn.shift N) (Syn.shift y) ≐
    multiply (Syn.shift c) (inst2 Q (var 0) (Syn.shift y)))

def supported (d J y : PTm n) := Fm.all (lt (var 0) (Syn.shift J) ⟶
  neg (grade B b (var 0) (Syn.shift y) ≐ Syn.shift d) ⟶
  inst2 Q (var 0) (Syn.shift y) ≐ scalarZero)

theorem compare_rows (d N J y : PTm n) (hom : Γ ⊢[PRAAx] singleDegree A a V d N y)
    (hs : Γ ⊢[PRAAx] compareSeries A B a b M v F P d N J y) :
    Γ ⊢[PRAAx] pairing (polynomial A a V) P N y ≐
      rowFirst (tensor (polynomial A a V) (source B b F) (transfer A B a b M v)) N J y := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  rw [multiply_at]
  refine Prf.eqTrans ?_ ((row_value _ _ _ _ _ _).eqSymm.eqTrans (row_sum_at _ _ _ _).eqSymm)
  have h := hom.allOpen.wk.impE hi
  have e := hs.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inst1] at h
  ipra_cases h as [z,ok] with [e]
  · have l := polynomial_zero A a V _ _ z
    exact (multiply_congr l (.eqRefl _)).eqTrans ((multiply_zero_left _).eqTrans
      ((multiply_congr l (.eqRefl _)).eqTrans (multiply_zero_left _)).eqSymm)
  · exact multiply_congr (.eqRefl _) (e.impE ok)

theorem compare_columns (d N J y c : PTm n) (hom : Γ ⊢[PRAAx] singleDegree A a V d N y)
    (hq : Γ ⊢[PRAAx] supported B b Q d J y)
    (hp : Γ ⊢[PRAAx] comparePolynomial A B a b M v V Q d N J y c) :
    Γ ⊢[PRAAx] covariant (polynomial A a V) (transfer A B a b M v) Q N J y c := by
  unfold covariant
  ipra_enter [hj] with [hom] using [subst_singleDegree]
  have e := hp.allOpen.wk.impE hj
  have f := hq.allOpen.wk.impE hj
  ipra_cases (eq_or_ne (grade B b (var 0) (Syn.shift y)) (Syn.shift d)) as [yes,no]
    with [hom,e,f]
  · exact e.impE yes
  · refine (transpose_off A B a b M v V _ _ _ _ hom no).eqTrans ?_
    exact ((multiply_congr (.eqRefl _) (f.impE no)).eqTrans (multiply_zero_right _)).eqSymm

theorem homogeneous_direction (d N J y p D r w U : PTm n)
    (hom : Γ ⊢[PRAAx] singleDegree A a V d N y)
    (hs : Γ ⊢[PRAAx] compareSeries A B a b M v F P d N J y)
    (hq : Γ ⊢[PRAAx] supported B b Q d J y)
    (hp : Γ ⊢[PRAAx] comparePolynomial A B a b M v V Q d N J y (scale p D d r w U)) :
    Γ ⊢[PRAAx] directionIdentity p D d r w U (pairing Q (source B b F) J y)
      (rationalJet (factorialTerms A a) P V N y) := by
  have h := compare_columns A B a b M v V Q _ _ _ _ _ hom hq hp
  have e := (compare_rows A B a b M v V F P _ _ _ _ hom hs).eqTrans
    ((RationalFiniteFubini.fubini _ _ _ _).eqTrans (covariant_column _ _ _ _ _ _ _ _ h))
  exact value_eq (e.eqTrans (multiply_associative _ _ _))

#print axioms compare_rows
#print axioms compare_columns
#print axioms homogeneous_direction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
