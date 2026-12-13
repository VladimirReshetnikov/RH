import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkRead

/-! Weight each coefficient by the value of its decoded monomial at an
arbitrary vector. For a surviving split this weight distributes across the
two factors. Zero coefficients require no regularity assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalPowerAlgebra (qmul_shuffle qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open MonomialValue (monomial subst_monomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (d U w x : PTm n) := monomial w (succ d) U (payload d U x)
ipra_subst weight [subst_monomial]

def weighted (P J d U w x : PTm n) := qmul (weight d U w x) (exponentCoefficient P J x)
ipra_subst weighted [subst_exponentCoefficient,subst_qmul]

theorem weighted_read (P J d U w i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) :
    Γ ⊢[PRAAx] weighted P J d U w (readIndex d U i) ≐
      qmul (exponentCoefficient P J (readIndex d U i)) (monomial w (succ d) U i) :=
  (qmul_congr (MonomialValue.monomial_congr (address_division d U d i hi).andE₂)
    (.eqRefl _)).eqTrans (qmul_commutative _ _)

theorem weight_split (P Q J K d U w x y : PTm n)
    (ha : Γ ⊢[PRAAx] support P J d U) (hb : Γ ⊢[PRAAx] support Q K d U)
    (h : Γ ⊢[PRAAx] lt (x+y) (cutoff d U)) :
    Γ ⊢[PRAAx] qmul (weight d U w (x+y))
      (qmul (exponentCoefficient P J x) (exponentCoefficient Q K y)) ≐
      qmul (weighted P J d U w x) (weighted Q K d U w y) := by
  unfold weighted
  refine Prf.eqTrans ?_ (qmul_shuffle (weight d U w x) (exponentCoefficient P J x)
    (weight d U w y) (exponentCoefficient Q K y)).eqSymm
  ipra_cases (eq_or_ne (exponentCoefficient P J x) qzero) as [z,nz] with [ha,hb,h]
  · have zero := (qmul_congr z (.eqRefl (exponentCoefficient Q K y))).eqTrans (qmul_zero_left _)
    exact ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqTrans
      ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqSymm
  ipra_cases (eq_or_ne (exponentCoefficient Q K y) qzero) as [v,nv] with [ha,hb,h,nz]
  · have zero := (qmul_congr (.eqRefl (exponentCoefficient P J x)) v).eqTrans (qmul_zero_right _)
    exact ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqTrans
      ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqSymm
  exact qmul_congr (regular_monomial w d U x y
    (support_at _ _ _ _ _ ha nz) (support_at _ _ _ _ _ hb nv) h) (.eqRefl _)

theorem weighted_term (P Q J K d U w e i : PTm n)
    (ha : Γ ⊢[PRAAx] support P J d U) (hb : Γ ⊢[PRAAx] support Q K d U)
    (h : Γ ⊢[PRAAx] lt e (cutoff d U)) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] qmul (weight d U w e) (paddedConvolutionTerm P Q J K e i) ≐
      qmul (weighted P J d U w i) (weighted Q K d U w (monus e i)) := by
  have eq := eq_add_of_le hi
  have ex : Γ ⊢[PRAAx] weight d U w e ≐ weight d U w (i + monus e i) := by
    exact MonomialValue.monomial_congr (congrAp2 remF eq (.eqRefl _))
  exact (qmul_congr ex (.eqRefl _)).eqTrans
    (weight_split _ _ _ _ _ _ _ _ _ ha hb (lt_congr eq (.eqRefl _) h))

#print axioms weighted_read
#print axioms weight_split
#print axioms weighted_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
