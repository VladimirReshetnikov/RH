import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerEvaluation
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics

/-! # Multiplication under Kronecker evaluation

Read the degree convolution by columns. Multiplicativity of monomial
weights is needed only where both factors have nonzero coefficients.
For homogeneous factors, it suffices that their combined total degree
fits the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open GaussianRationalHorner (qzero subst_qzero qmul subst_qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiplyBody multiply_body_at)
open GaussianRationalFubini (column columnBody row_entry column_entry row_sum_at column_sum_at rowFirst)
open RetainedGaussianZeroTail (sum_without_zero_tail zeroTail)
open GaussianRationalDegreeConvolution (degreeTerm subst_degreeTerm product_exponent_at_degree)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient
  exponent_inside exponent_outside data subst_data)
open GaussianRationalPolynomialProduct (product subst_product)
open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem offset_sum (F G : PTm 2) (i M x y : PTm n)
    (zeroes : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      inst2 F (var 0) (Syn.shift x) ≐ qzero))
    (shifted : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 F (Syn.shift i + var 0) (Syn.shift x) ≐ inst2 G (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] sum F (i+M) x ≐ sum G M y := by
  ipra_induct_upto M using [subst_sum]
  · ipra_rw [add_zero] using [subst_sum]
    refine Prf.eqTrans ?_ ((GaussianRationalFiniteSum.sum_zero F x).eqTrans
      (GaussianRationalFiniteSum.sum_zero G y).eqSymm)
    refine sum_without_zero_tail F _ _ _ (zero_le _) ?_
    unfold zeroTail
    ipra_enter [hj,_lo] using [subst_qzero]
    exact zeroes.allOpen.wk.wk.impE hj
  · ipra_step [ih,hj] using [subst_sum]
    ipra_rw [add_succ] using [subst_sum]
    exact (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih (shifted.allOpen.wk.wk.impE hj)).eqTrans
        (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm)

def convolutionData (w b N P Q d k : PTm n) :=
  pairT (point w b N) (pairT (pairT P d) (pairT Q k))
ipra_subst convolutionData

def convolutionGrid : PTm 3 :=
  let x := fstT (var 2)
  let p := fstT (sndT (var 2))
  let q := sndT (sndT (var 2))
  qmul (inst2 weight (var 0) x)
    (degreeTerm (fstT p) (fstT q) (sndT p) (sndT q) (var 0) (var 1))

theorem convolution_at (w b N P Q d k e i : PTm n) :
    Γ ⊢[PRAAx] inst3 convolutionGrid e i (convolutionData w b N P Q d k) ≐
      qmul (monomial w b N e) (degreeTerm P Q d k e i) := by
  ipra_eval [convolutionGrid,convolutionData,point,weight,subst_monomial,subst_inst2,subst_qmul,
    subst_degreeTerm]

theorem convolution_row (w b N P Q d k e : PTm n) (he : Γ ⊢[PRAAx] le e (d+k)) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row convolutionGrid e (succ d)
      (convolutionData w b N P Q d k) ≐
      qmul (monomial w b N e) (exponentCoefficient (product P Q d k) (d+k) e) := by
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    (product_exponent_at_degree _ _ _ _ _ he).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply degreeBody _ _ (data P Q d k e))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_convolutionData,subst_monomial,subst_pairT,subst_data]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((convolution_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (degree_body_at _ _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

theorem convolution_rows (w b N P Q d k : PTm n) :
    Γ ⊢[PRAAx] value w b N (product P Q d k) (d+k) ≐
      rowFirst convolutionGrid (succ (d+k)) (succ d) (convolutionData w b N P Q d k) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [he] using [subst_pairT,subst_convolutionData,subst_point,subst_product]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (term_at _ _ _ _ _ _).eqTrans ((convolution_row _ _ _ _ _ _ _ _
    (Common.le_of_lt_succ he)).eqSymm.eqTrans (row_sum_at _ _ _ _).eqSymm)

theorem low_cell (w b N P Q d k i e : PTm n) (he : Γ ⊢[PRAAx] lt e i) :
    Γ ⊢[PRAAx] inst2 (columnBody convolutionGrid) e
      (pairT i (convolutionData w b N P Q d k)) ≐ qzero :=
  (column_entry _ _ _ _).eqTrans ((convolution_at _ _ _ _ _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (term_after _ _ _ _ _ _ he)).eqTrans (qmul_zero_right _)))

theorem high_cell (w b N P Q d k i e : PTm n) (he : Γ ⊢[PRAAx] le (i + succ k) e) :
    Γ ⊢[PRAAx] inst2 (columnBody convolutionGrid) e
      (pairT i (convolutionData w b N P Q d k)) ≐ qzero := by
  have h := le_trans (le_add_right _ _) he
  have hk : Γ ⊢[PRAAx] lt k (monus e i) := by ipra_le sl he with - natEq (eq_add_of_le h)
  refine (column_entry _ _ _ _).eqTrans ((convolution_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine (qmul_congr (.eqRefl _) ((term_inside _ _ _ _ _ _ h).eqTrans ?_)).eqTrans (qmul_zero_right _)
  exact (qmul_congr (.eqRefl _) (exponent_outside _ _ _ hk)).eqTrans (qmul_zero_right _)

theorem shifted_cell (w b N P Q d k i j : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] inst2 (columnBody convolutionGrid) (i+j)
      (pairT i (convolutionData w b N P Q d k)) ≐
      qmul (monomial w b N (i+j)) (qmul (exponentCoefficient P d i) (exponentCoefficient Q k j)) := by
  refine (column_entry _ _ _ _).eqTrans ((convolution_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine qmul_congr (.eqRefl _) ((term_inside _ _ _ _ _ _ (le_add_right _ _)).eqTrans ?_)
  refine qmul_congr (exponent_inside _ _ _ hi).eqSymm ?_
  ipra_rw [add_monus'] using [subst_exponentCoefficient]

def splits (w b N P Q d k i j : PTm n) :=
  neg (exponentCoefficient P d i ≐ qzero) ⟶ neg (exponentCoefficient Q k j ≐ qzero) ⟶
    monomial w b N (i+j) ≐ qmul (monomial w b N i) (monomial w b N j)
ipra_subst splits

def compatible (w b N P Q d k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ k)) ⟶
    splits (Syn.shift w) (Syn.shift b) (Syn.shift N) (Syn.shift P) (Syn.shift Q)
      (Syn.shift d) (Syn.shift k) (Syn.shift i) (var 0))
ipra_subst compatible [Syn.subst_shift,Syn.shift_subst]

theorem distribute_weight (x y z a c : PTm n)
    (h : Γ ⊢[PRAAx] neg (a ≐ qzero) ⟶ neg (c ≐ qzero) ⟶ x ≐ qmul y z) :
    Γ ⊢[PRAAx] qmul x (qmul a c) ≐ qmul (qmul y a) (qmul z c) := by
  ipra_cases (eq_or_ne a qzero) as [ha,ha] with [h]
  · exact (qmul_congr (.eqRefl _) ((qmul_congr ha (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
      ((qmul_zero_right _).eqTrans ((qmul_congr ((qmul_congr (.eqRefl _) ha).eqTrans
        (qmul_zero_right _)) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm)
  ipra_cases (eq_or_ne c qzero) as [hc,hc] with [h,ha]
  · exact (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) hc).eqTrans (qmul_zero_right _))).eqTrans
      ((qmul_zero_right _).eqTrans ((qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) hc).eqTrans
        (qmul_zero_right _))).eqTrans (qmul_zero_right _)).eqSymm)
  exact (qmul_congr ((h.impE ha).impE hc) (.eqRefl _)).eqTrans (qmul_shuffle _ _ _ _)

theorem scaled_cell (w b N P Q d k i j : PTm n) (hi : Γ ⊢[PRAAx] le i d)
    (hc : Γ ⊢[PRAAx] splits w b N P Q d k i j) :
    Γ ⊢[PRAAx] inst2 (columnBody convolutionGrid) (i+j)
      (pairT i (convolutionData w b N P Q d k)) ≐
      inst2 (multiplyBody terms) j (pairT
        (inst2 terms i (pairT (point w b N) (pairT P d))) (pairT (point w b N) (pairT Q k))) :=
  (shifted_cell _ _ _ _ _ _ _ _ _ hi).eqTrans ((distribute_weight _ _ _ _ _ hc).eqTrans
    ((multiply_body_at _ _ _ _).eqTrans (qmul_congr (term_at _ _ _ _ _ _) (term_at _ _ _ _ _ _))).eqSymm)

theorem convolution_column (w b N P Q d k i : PTm n) (hi : Γ ⊢[PRAAx] le i d)
    (hc : Γ ⊢[PRAAx] compatible w b N P Q d k i) :
    Γ ⊢[PRAAx] column convolutionGrid i (succ (d+k)) (convolutionData w b N P Q d k) ≐
      qmul (inst2 terms i (pairT (point w b N) (pairT P d))) (value w b N Q k) := by
  refine Prf.eqTrans ?_ (sum_multiply terms _ (succ k) (pairT (point w b N) (pairT Q k)))
  refine Prf.eqTrans ?_ (offset_sum (columnBody convolutionGrid) _ i (succ k)
    (pairT i (convolutionData w b N P Q d k)) _ ?_ ?_)
  · refine sum_without_zero_tail _ _ _ _ (by ipra_le sl hi) ?_
    unfold zeroTail
    ipra_enter [_ha,h] using [subst_pairT,subst_convolutionData,subst_qzero]
    rw [← GaussianRationalFubini.column_body_at]
    exact high_cell _ _ _ _ _ _ _ _ _ h
  · ipra_enter [he] using [subst_pairT,subst_convolutionData,subst_qzero]
    rw [← GaussianRationalFubini.column_body_at]
    exact low_cell _ _ _ _ _ _ _ _ _ he
  · ipra_enter [hj] with [hi] using [subst_pairT,subst_convolutionData,subst_point,subst_inst2]
    rw [← GaussianRationalFubini.column_body_at]
    exact scaled_cell _ _ _ _ _ _ _ _ _ hi (hc.allOpen.wk.impE hj)

theorem product_value (w b N P Q d k : PTm n)
    (hc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
      compatible (Syn.shift w) (Syn.shift b) (Syn.shift N) (Syn.shift P) (Syn.shift Q)
        (Syn.shift d) (Syn.shift k) (var 0))) :
    Γ ⊢[PRAAx] value w b N (product P Q d k) (d+k) ≐
      qmul (value w b N P d) (value w b N Q k) := by
  refine (convolution_rows _ _ _ _ _ _ _).eqTrans ((GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ ((sum_multiply terms (value w b N Q k) (succ d)
    (pairT (point w b N) (pairT P d))).eqTrans (qmul_commutative _ _))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_convolutionData,subst_point,subst_value]
  rw [← GaussianRationalFubini.column_sum_body_at]
  refine (column_sum_at _ _ _ _).eqTrans ((convolution_column _ _ _ _ _ _ _ _
    (Common.le_of_lt_succ hi) (hc.allOpen.wk.impE hi)).eqTrans ?_)
  exact (qmul_commutative _ _).eqTrans (multiply_body_at _ _ _ _).eqSymm

/-- Every nonzero coefficient encodes a monomial of total degree h. -/
def homogeneous (P d T N h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
    neg (exponentCoefficient (Syn.shift P) (Syn.shift d) (var 0) ≐ qzero) ⟶
    word (Syn.shift T) (Syn.shift N) (var 0) (Syn.shift h))

ipra_subst homogeneous [Syn.subst_shift,Syn.shift_subst,subst_exponentCoefficient,subst_qzero,subst_word]

theorem homogeneous_at {P d T N h i : PTm n} (H : Γ ⊢[PRAAx] homogeneous P d T N h)
    (hi : Γ ⊢[PRAAx] lt i (succ d)) (nz : Γ ⊢[PRAAx] neg (exponentCoefficient P d i ≐ qzero)) :
    Γ ⊢[PRAAx] word T N i h := by
  ipra_elim H at i with [hi,nz] using [homogeneous,subst_exponentCoefficient,subst_qzero,subst_word]

theorem homogeneous_product_value (w T N P Q d k a c : PTm n)
    (hp : Γ ⊢[PRAAx] homogeneous P d T N a) (hq : Γ ⊢[PRAAx] homogeneous Q k T N c)
    (room : Γ ⊢[PRAAx] le (a+c) T) :
    Γ ⊢[PRAAx] value w (succ T) N (product P Q d k) (d+k) ≐
      qmul (value w (succ T) N P d) (value w (succ T) N Q k) := by
  apply product_value
  ipra_enter [hi] with [hp,hq,room] using [subst_compatible,subst_homogeneous]
  unfold compatible
  ipra_enter [hj] with [hi,hp,hq,room] using [subst_splits,subst_homogeneous]
  unfold splits
  ipra_enter [a,b] with [hi,hj,hp,hq,room]
  exact monomial_add _ (homogeneous_at hp hi a) (homogeneous_at hq hj b) room

#print axioms offset_sum
#print axioms product_value
#print axioms homogeneous_product_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
