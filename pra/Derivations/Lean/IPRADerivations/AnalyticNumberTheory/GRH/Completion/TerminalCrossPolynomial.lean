import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDeterminantTermsGaussianEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! Multiply and sum rational polynomial entries before evaluating them
at a Gaussian sample. Declared coefficient widths are used throughout,
including for the empty inner product. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (evaluate hornerF horner_congr_entries qadd qmul qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_dot_zero scalar_dot_succ subst_scalarDot)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalPolynomialBuffersGaussianEmbedding
  (embeddedEntries zeros added subst_added subst_zeros zeros_embedded_entries added_embedded_entries)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embedded_entries_to_codes coefficients_congr)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length subst_coefficients)
open RationalPolynomialProductGaussianEmbedding (product product_embedded_entries subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (P d z : PTm n) := evaluate (coefficients P (succ d)) z

ipra_subst value [GaussianRationalHorner.subst_evaluate,subst_coefficients]

theorem congr {P Q d z : PTm n} (e : Γ ⊢[PRAAx] P ≐ Q) :
    Γ ⊢[PRAAx] value P d z ≐ value Q d z :=
  evaluate_congr (coefficients_congr e (.eqRefl _)) (.eqRefl _)

theorem transport (C G d z : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (h : Γ ⊢[PRAAx] embeddedEntries C G (succ d)) :
    Γ ⊢[PRAAx] value C d z ≐ evaluate G z :=
  (congrAp3 hornerF (coefficients_length C (succ d)) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_congr_entries _ _ z _ _ (embedded_entries_to_codes _ _ _ h) (le_refl _)).eqTrans
      (congrAp3 hornerF hG.eqSymm (.eqRefl _) (.eqRefl _)))

theorem empty (d z : PTm n) : Γ ⊢[PRAAx] value (zeros (succ d)) d z ≐ qzero :=
  (transport _ _ _ _ (GaussianRationalPolynomialBuffers.zeros_length _) (zeros_embedded_entries _)).eqTrans
    (GaussianRationalPolynomialBuffers.zeros_evaluation _ _)

theorem add (A B d z : PTm n) :
    Γ ⊢[PRAAx] value (added A B (succ d)) d z ≐ qadd (value A d z) (value B d z) :=
  (transport _ _ _ _ (GaussianRationalPolynomialBuffers.added_length _ _ _) (added_embedded_entries _ _ _)).eqTrans
    (GaussianRationalPolynomialBuffers.added_evaluation _ _ _ _ (coefficients_length _ _) (coefficients_length _ _))

theorem mul (A B d f z : PTm n) :
    Γ ⊢[PRAAx] value (product A B d f) (d+f) z ≐ qmul (value A d z) (value B f z) :=
  (transport _ _ _ _ (GaussianRationalPolynomialProduct.product_length _ _ _ _)
    (product_embedded_entries _ _ _ _)).eqTrans
      (GaussianRationalPolynomialProduct.product_evaluation _ _ _ _ _
        (coefficients_length _ _) (coefficients_length _ _))

def data (P Q d i j : PTm n) := pairT d (pairT (pairT P Q) (pairT i j))

def step (P Q d i j t u : PTm n) :=
  added u (product (cell P t i) (cell Q t j) d d) (succ (d+d))

def startBody : PTm 1 := zeros (succ (fstT (var 0)+fstT (var 0)))

def stepBody : PTm 3 :=
  let x := sndT (var 2)
  step (fstT (fstT x)) (sndT (fstT x)) (fstT (var 2)) (fstT (sndT x)) (sndT (sndT x)) (var 0) (var 1)

def dot (P Q d i j h : PTm n) := ap2 (rec2 startBody stepBody) h (data P Q d i j)

ipra_subst data
ipra_subst step [subst_added,subst_product,subst_cell]
ipra_subst dot [subst_data]

theorem dot_zero (P Q d i j : PTm n) :
    Γ ⊢[PRAAx] dot P Q d i j zero ≐ zeros (succ (d+d)) := by
  refine (rec2_zero startBody stepBody (data P Q d i j)).eqTrans ?_
  ipra_congr (zeros (succ (var 0+var 0)) : PTm 1)
    with [fst_pair d (pairT (pairT P Q) (pairT i j))]
    using [startBody,subst_zeros,data]

theorem dot_succ (P Q d i j h : PTm n) :
    Γ ⊢[PRAAx] dot P Q d i j (succ h) ≐ step P Q d i j h (dot P Q d i j h) := by
  have tail := snd_pair (Γ := Γ) d (pairT (pairT P Q) (pairT i j))
  refine (rec2_succ startBody stepBody h (data P Q d i j)).eqTrans ?_
  ipra_congr (step (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [tail.fstE.fstE,tail.fstE.sndE,fst_pair d (pairT (pairT P Q) (pairT i j)),
      tail.sndE.fstE,tail.sndE.sndE,.eqRefl h,.eqRefl (dot P Q d i j h)]
    using [stepBody,subst_step,dot,data]

theorem evaluation (P Q d i j h z X Y : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      (cell (Syn.shift X) (Syn.shift i) (var 0) ≐
          value (cell (Syn.shift P) (var 0) (Syn.shift i)) (Syn.shift d) (Syn.shift z) ⋏
        cell (Syn.shift Y) (var 0) (Syn.shift j) ≐
          value (cell (Syn.shift Q) (var 0) (Syn.shift j)) (Syn.shift d) (Syn.shift z)))) :
    Γ ⊢[PRAAx] value (dot P Q d i j h) (d+d) z ≐ scalarDot X Y h i j := by
  ipra_induct_upto h
  · exact (congr (dot_zero _ _ _ _ _)).eqTrans ((empty _ _).eqTrans (scalar_dot_zero _ _ _ _).eqSymm)
  · ipra_step [ih,ht] using [subst_value,subst_dot,subst_scalarDot]
    have row := rows.allOpen.wk.wk.impE ht
    exact (congr (dot_succ _ _ _ _ _ _)).eqTrans ((add _ _ _ _).eqTrans
      ((qadd_congr ih ((mul _ _ _ _ _).eqTrans (qmul_congr row.andE₁.eqSymm row.andE₂.eqSymm))).eqTrans
        (scalar_dot_succ _ _ _ _ _).eqSymm))

#print axioms evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPolynomial
