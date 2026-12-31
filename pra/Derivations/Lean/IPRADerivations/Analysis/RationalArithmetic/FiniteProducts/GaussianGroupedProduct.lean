import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianMonomial

/-! # Partitioning a Gaussian product by a bounded key

An assignment sends each factor to one of M groups. Multiplying the
products of the groups recovers the original product, including when
some groups are empty or some factors are zero. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.GaussianGroupedProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue (paired_product)
open LeanProofs.IPRA.Foundations.NaturalHistogram (hits)
open GaussianMonomial (monomial indicator_monomial)
open private hit_power from IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianMonomial
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalHorner (qmul)
open GaussianRationalProductAlgebra (product_one_of_terms)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianTranslatedNonconstant (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (f g : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  power (inst2 f (var 0) (fstT x)) (eqb (inst2 g (var 0) (sndT x)) (fstT (var 1)))

def groups (f g : PTm 2) : PTm 2 :=
  qprod (factor f g) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def grouped (f g : PTm 2) (N M x y : PTm n) :=
  qprod (groups f g) M (pairT N (pairT x y))

ipra_subst grouped

theorem factor_at (f g : PTm 2) (i j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (factor f g) j (pairT i (pairT x y)) ≐
      power (inst2 f j x) (eqb (inst2 g j y) i) := by
  ipra_eval! [factor,subst_power,subst_inst2,subst_eqb]

theorem groups_at (f g : PTm 2) (N i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (groups f g) i (pairT N (pairT x y)) ≐
      qprod (factor f g) N (pairT i (pairT x y)) := by
  ipra_eval [groups,subst_qprod]

theorem grouped_succ (f g : PTm 2) (N M x y : PTm n) :
    Γ ⊢[PRAAx] grouped f g (succ N) M x y ≐ qmul (grouped f g N M x y)
      (monomial (var 1) (colB (hits g)) M (inst2 f N x) (pairT N y)) := by
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_inst2]
  refine (groups_at _ _ _ _ _ _).eqTrans ((product_succ _ _ _).eqTrans
    (qmul_congr (groups_at _ _ _ _ _ _).eqSymm ?_))
  refine (factor_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (hit_power _ _ _ _ _ _).eqSymm)
  exact .eqRefl _

theorem product_groups (f g : PTm 2) (N M x y : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift M))) :
    Γ ⊢[PRAAx] grouped f g N M x y ≐ qprod f N x := by
  ipra_induct_upto N using [subst_grouped,subst_qprod]
  · refine Prf.eqTrans ?_ (product_zero _ _).eqSymm
    apply product_one_of_terms
    ipra_enter [_hi]
    exact (groups_at _ _ _ _ _ _).eqTrans (product_zero _ _)
  · ipra_step [ih,_hj] using [subst_grouped,subst_qprod]
    exact ipra_chain [grouped_succ _ _ _ _ _ _,
      qmul_congr ih (indicator_monomial _ _ _ _ _ _ fit.atBoundedStep),
      qmul_recode_right _ _,← product_succ _ _ _]

#print axioms subst_grouped
#print axioms factor_at
#print axioms groups_at
#print axioms grouped_succ
#print axioms product_groups

end LeanProofs.IPRA.Analysis.GaussianGroupedProduct
