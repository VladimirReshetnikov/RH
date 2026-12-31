import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerMonomial
import IPRADerivations.Core.Chain
import IPRADerivations.Foundations.NaturalHistogram

/-! # Gaussian monomials from multiplicities

Products of monomials with common bases add their exponents. Applied to
the incidence matrix of a list of indices, this regroups its factors by
multiplicity. The input codes may be raw and the factors may vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.GaussianMonomial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue (paired_product)
open LeanProofs.IPRA.Foundations.FamilyComposition (mapFamily map_family_at)
open LeanProofs.IPRA.Foundations.NaturalHistogram (hits indicator_at)
open LeanProofs.IPRA.PairedSum (fstB sndB inst2_fstB inst2_sndB)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ product_canonical
  product_index_congr product_split offset_at raw_one_left product_recode product_congr_bounded)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (power_add qmul_commutative)
open GaussianRationalProductAlgebra (product_one_of_terms)
open GaussianRationalReciprocal (power powerF subst_power power_zero power_succ)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianTranslatedNonconstant (recode recode_congr recode_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powers (f e : PTm 2) : PTm 2 := power (fstB f) (sndB e)

def monomial (f e : PTm 2) (N x y : PTm n) := qprod (powers f e) N (pairT x y)

ipra_subst monomial

theorem powers_at (f e : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (powers f e) i (pairT x y) ≐ power (inst2 f i x) (inst2 e i y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (powers f e) ≐ _
  rw [powers,subst_power]
  change Γ ⊢[PRAAx] power (inst2 (fstB f) i (pairT x y)) (inst2 (sndB e) i (pairT x y)) ≐ _
  rw [inst2_fstB,inst2_sndB]
  exact congrAp2 powerF (congrInst2 e (.eqRefl _) (snd_pair _ _))
    (congrInst2 f (.eqRefl _) (fst_pair _ _))

theorem exponent_congr (f e g : PTm 2) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 e (var 0) (Syn.shift y) ≐ inst2 g (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] monomial f e N x y ≐ monomial f g N x z := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi]
  exact ipra_chain [powers_at _ _ _ _ _,congrAp2 powerF (h.allOpen.wk.impE hi) (.eqRefl _),
    ← powers_at _ _ _ _ _]

theorem empty_columns (f : PTm 2) (a : PTm 3) (N x y : PTm n) :
    Γ ⊢[PRAAx] monomial f (oB a) N x (pairT zero y) ≐ qone := by
  apply product_one_of_terms
  ipra_enter [_hi]
  exact ipra_chain [powers_at _ _ _ _ _,
    congrAp2 powerF ((oB_at _ _ _ _).eqTrans (sum_zero _ _)) (.eqRefl _), power_zero _]

theorem add_column (f : PTm 2) (a : PTm 3) (N j x y : PTm n) :
    Γ ⊢[PRAAx] monomial f (oB a) N x (pairT (succ j) y) ≐
      qmul (monomial f (oB a) N x (pairT j y)) (monomial f (colB a) N x (pairT j y)) := by
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [_hi]
  exact ipra_chain [powers_at _ _ _ _ _,
    congrAp2 powerF (ipra_chain [oB_at _ _ _ _, sum_succ' _ _ _,
      congrAdd (oB_at _ _ _ _).eqSymm ((Fubini.row_pt _ _ _ _).eqTrans
        (Fubini.col_pt _ _ _ _).eqSymm)]) (.eqRefl _),
    power_add _ _ _, ← qmul_congr (powers_at _ _ _ _ _) (powers_at _ _ _ _ _)]

/-- One monomial per column of a rectangular array of exponents. -/
theorem product_columns (f : PTm 2) (a : PTm 3) (t : PTm 2) (N d x y z : PTm n)
    (each : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      inst2 t (var 0) (Syn.shift z) ≐
        monomial f (colB a) (Syn.shift N) (Syn.shift x) (pairT (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] qprod t d z ≐ monomial f (oB a) N x (pairT d y) := by
  ipra_induct_upto d using [subst_qprod,subst_monomial]
  · exact (product_zero _ _).eqTrans (empty_columns _ _ _ _ _).eqSymm
  · ipra_step [ih,_hj] using [subst_qprod,subst_monomial]
    exact ipra_chain [product_succ _ _ _,qmul_congr ih each.atBoundedStep,← add_column _ _ _ _ _ _]

private theorem hit_power (f g : PTm 2) (u j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (powers f (colB (hits g))) u (pairT x (pairT j y)) ≐
      power (inst2 f u x) (eqb (inst2 g j y) u) :=
  (powers_at _ _ _ _ _).eqTrans (congrAp2 powerF
    (ipra_chain [Fubini.col_pt _ _ _ _,← Fubini.row_pt _ _ _ _,indicator_at _ _ _ _]) (.eqRefl _))

private theorem miss (f g : PTm 2) {u j : PTm n} (x y : PTm n)
    (h : Γ ⊢[PRAAx] neg (inst2 g j y ≐ u)) :
    Γ ⊢[PRAAx] inst2 (powers f (colB (hits g))) u (pairT x (pairT j y)) ≐ qone :=
  ipra_chain [hit_power _ _ _ _ _ _, congrAp2 powerF (eqb_of_ne h) (.eqRefl _), power_zero _]

theorem indicator_monomial (f g : PTm 2) (N j x y : PTm n)
    (h : Γ ⊢[PRAAx] lt (inst2 g j y) N) :
    Γ ⊢[PRAAx] monomial f (colB (hits g)) N x (pairT j y) ≐ recode (inst2 f (inst2 g j y) x) := by
  let k := inst2 g j y
  let t := powers f (colB (hits g))
  let z := pairT x (pairT j y)
  have left : Γ ⊢[PRAAx] qprod t k z ≐ qone := by
    apply product_one_of_terms
    unfold z k t
    ipra_enter [hi] using [subst_inst2]
    exact miss _ _ _ _ (Order.ne_symm (Common.ne_of_lt hi))
  have right : Γ ⊢[PRAAx] qprod (offB t) (monus N (succ k)) (pairT (succ k) z) ≐ qone := by
    apply product_one_of_terms
    unfold z k t
    ipra_enter [_hi] using [subst_inst2]
    exact (offset_at _ _ _ _).eqTrans (miss _ _ _ _ (Common.ne_of_lt (le_add_right _ _)))
  have center : Γ ⊢[PRAAx] inst2 t k z ≐ recode (inst2 f k x) :=
    ipra_chain [hit_power _ _ _ _ _ _,congrAp2 powerF (eqb_of_eq (.eqRefl _)) (.eqRefl _),
      power_succ _ _,qmul_congr (power_zero _) (.eqRefl _),raw_one_left _]
  exact ipra_chain [product_index_congr t (eq_add_of_le h) (.eqRefl z),product_split _ _ _ _,
    qmul_congr (.eqRefl _) right,qmul_one_right _ (product_canonical _ _ _),product_succ _ _ _,
    qmul_congr left center,qmul_commutative _ _,qmul_one_right _ (recode_canonical _)]

/-- A product over a list of indices equals the monomial whose exponents
count the occurrences of those indices. -/
theorem product_histogram (f g : PTm 2) (N J x y : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N))) :
    Γ ⊢[PRAAx] qprod (mapFamily f g) J (pairT x y) ≐
      monomial f (oB (hits g)) N x (pairT J y) := by
  refine (product_recode _ _ _).eqSymm.eqTrans (product_columns _ _ _ _ _ _ _ _ ?_)
  ipra_enter [hi]
  exact (recode_congr (map_family_at _ _ _ _ _)).eqTrans
    (indicator_monomial _ _ _ _ _ _ (fit.allOpen.wk.impE hi)).eqSymm

#print axioms subst_monomial
#print axioms powers_at
#print axioms exponent_congr
#print axioms empty_columns
#print axioms add_column
#print axioms product_columns
#print axioms indicator_monomial
#print axioms product_histogram

end LeanProofs.IPRA.Analysis.GaussianMonomial
