import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientColumn
import IPRADerivations.Foundations.LabelRows

/-! # Translation responses indexed by class

An entry of the selected list A is a matrix with one row for each
translation in the support. An entry of the auxiliary list is a
single row of observations. Pulling either list back by F gives
the response data in group order. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell labelRows label_row_at label_cell_at)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open TerminalGeneratorProjection (target subst_target)
open TerminalThetaPolynomial (support response subst_support subst_response)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U M S N t : PTm n}

def supportProduct : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let m := fstT (fstT b)
  let i := sndT (fstT b)
  qmul (target (cell (fstT a) (var 0) (sndT b)) m i) (target (cell (sndT a) (var 0) zero) m i)

def supportSum (M S m i j X : PTm n) :=
  sum supportProduct X (pairT (pairT M S) (pairT (pairT m i) j))

ipra_subst supportSum [subst_sum]

theorem support_product_at (M S m i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 supportProduct x (pairT (pairT M S) (pairT (pairT m i) j)) ≐
      qmul (target (cell M x j) m i) (target (cell S x zero) m i) := by
  ipra_eval! [supportProduct,subst_qmul,subst_target,subst_cell]

theorem translate_sum (m i j X : PTm n)
    (e : Γ ⊢[PRAAx] response U t ≐ M) (s : Γ ⊢[PRAAx] support U ≐ S) :
    Γ ⊢[PRAAx] TerminalGeneratorTranslate.sum U m i t j X ≐ supportSum M S m i j X := by
  unfold TerminalGeneratorTranslate.sum supportSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hx] with [e,s] using [subst_support,subst_response,TerminalGeneratorTranslate.subst_data]
  ipra_scope x sh Δ shifting [U,m,i,t,j,M,S]
  refine (TerminalGeneratorTranslate.at_body U' m' i' t' j' x).eqTrans ?_
  unfold TerminalGeneratorTranslate.pair
  ipra_rw [e,s] using [subst_qmul,subst_target,subst_cell]
  exact (support_product_at M' S' m' i' j' x).eqSymm

def supportArgs (A S m i X : PTm n) :=
  pairT (pairT A S) (pairT (pairT m i) X)

def supportValue : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  supportSum (entry (fstT a) (var 0)) (sndT a) (fstT (fstT b)) (sndT (fstT b)) (var 1) (sndT b)

def directValue : PTm 3 :=
  target (cell (fstT (var 2)) (var 0) (var 1)) (fstT (sndT (var 2))) (sndT (sndT (var 2)))

theorem selected_read (c F : PTm 2) (A S m i y w j X : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    let U := packet c (labelRows F N y A) S m N w
    Γ ⊢[PRAAx] TerminalGeneratorTranslate.sum U m i t j X ≐
      inst3 supportValue (inst2 F t y) j (supportArgs A S m i X) := by
  intro U
  have e : Γ ⊢[PRAAx] response U t ≐ entry A (inst2 F t y) :=
    (entry_congr (fst_pair _ _) (.eqRefl _)).eqTrans (label_row_at F y A ht)
  have s : Γ ⊢[PRAAx] support U ≐ S :=
    (snd_pair (labelRows F N y A) (pairT S (column c m N w))).fstE
  refine (translate_sum m i j X e s).eqTrans (Prf.eqSymm ?_)
  ipra_eval! [supportValue,supportArgs,subst_supportSum,subst_entry]

theorem direct_read (F : PTm 2) (A m i y j : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] target (cell (labelRows F N y A) t j) m i ≐
      inst3 directValue (inst2 F t y) j (pairT A (pairT m i)) := by
  ipra_rw [label_cell_at F y A j ht] using [subst_target]
  apply Prf.eqSymm
  ipra_eval! [directValue,subst_target,subst_cell]

#print axioms support_product_at
#print axioms translate_sum
#print axioms selected_read
#print axioms direct_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
