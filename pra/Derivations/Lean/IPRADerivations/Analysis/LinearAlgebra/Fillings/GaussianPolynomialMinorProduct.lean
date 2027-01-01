import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianPolynomialMinorSelection
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors
import IPRADerivations.Analysis.Polynomials.Products.GaussianIntegralFold

/-! # Products of selected minors of polynomial matrices

The sum of the degree bounds depends only on the column heights
and the degree of the matrix entries. All pairs of fillings can
therefore use coefficient buffers of the same length. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialFilling

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianFillingAction (factor subst_factor value factor_at)
open GaussianIntegralProduct (fold_integral)
open GaussianPolynomialMatrixColumn (integralTable subst_integralTable)
open GaussianPolynomialProductFold (fold subst_fold fold_length fold_evaluation matchesAt)
open GaussianRationalHorner (evaluate subst_evaluate)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at)
open TerminalFillingProductAction (height subst_height dimension subst_dimension)
open private factors from IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors

variable {n : ℕ} {Γ : List (Fm PTm n)} {D Y A P Q d L z : PTm n}

def integralInputs (D Y d L : PTm n) :=
  let m := dimension (entry (Syn.shift D) (var 0))
  Fm.all (lt (var 0) (Syn.shift d) ⟶ integralTable (entry (Syn.shift Y) (var 0)) m m (Syn.shift L))

def inputValues (D Y A d z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    samples (entry (Syn.shift Y) (var 0)) (entry (Syn.shift A) (var 0))
      (dimension (entry (Syn.shift D) (var 0))) (Syn.shift z))

ipra_subst integralInputs [subst_dimension,subst_entry,subst_integralTable]
ipra_subst inputValues [subst_dimension,subst_entry,subst_samples]

private def input (D Y P Q L : PTm n) := pairT (pairT D L) (pairT Y (pairT P Q))
ipra_subst input

private def factorBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let read := fun a => entry a (var 0)
  minor (read (fstT y)) (read (fstT (sndT y))) (read (sndT (sndT y)))
    (height (read (fstT x))) (sndT x)

private def boundBody : PTm 2 :=
  let x := fstT (var 1)
  height (entry (fstT x) (var 0)) * sndT x

def bound (D d L : PTm n) := ap2 (sumF boundBody) d (input D zero zero zero L)

def minorProduct (D Y P Q d L : PTm n) :=
  fold factorBody boundBody d (input D Y P Q L)

ipra_subst bound [subst_ap2,subst_input]
ipra_subst minorProduct [subst_fold,subst_input]

private theorem read_factor (D Y P Q L k : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody k (input D Y P Q L) ≐
      minor (entry Y k) (entry P k) (entry Q k) (height (entry D k)) L := by
  ipra_eval [factorBody,input,subst_minor,subst_entry,subst_height]

private theorem read_bound (D Y P Q L k : PTm n) :
    Γ ⊢[PRAAx] inst2 boundBody k (input D Y P Q L) ≐ height (entry D k) * L := by
  ipra_eval [boundBody,input,subst_entry,subst_height]

private theorem uniform (D Y P Q d L : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF boundBody) d (input D Y P Q L) ≐ bound D d L := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hk] using [subst_input]
  exact (read_bound _ _ _ _ _ _).eqTrans (read_bound _ _ _ _ _ _).eqSymm

theorem product_length (D Y P Q d L : PTm n) :
    Γ ⊢[PRAAx] length (minorProduct D Y P Q d L) ≐ succ (bound D d L) :=
  (fold_length _ _ _ _).eqTrans (congrSucc (uniform _ _ _ _ _ _))

theorem product_integral (h : Γ ⊢[PRAAx] integralInputs D Y d L)
    (p : Γ ⊢[PRAAx] diagramRowValid D P d) (q : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] prefixIntegral (minorProduct D Y P Q d L) (bound D d L) := by
  ipra_rw [← uniform D Y P Q d L] using [subst_prefixIntegral]
  unfold minorProduct
  apply fold_integral
  unfold integralInputs at h
  ipra_enter [hk] with [p,q] using [subst_input,subst_diagramRowValid,subst_prefixIntegral]
  ipra_rw [read_factor,read_bound] using [subst_prefixIntegral]
  exact minor_integral (h.allOpen.wk.impE hk) (diagram_row_at _ _ _ _ p hk) (diagram_row_at _ _ _ _ q hk)

theorem product_value (h : Γ ⊢[PRAAx] integralInputs D Y d L)
    (e : Γ ⊢[PRAAx] inputValues D Y A d z)
    (p : Γ ⊢[PRAAx] diagramRowValid D P d) (q : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] evaluate (minorProduct D Y P Q d L) z ≐ value D A P Q d := by
  unfold minorProduct value
  apply fold_evaluation
  unfold matchesAt
  unfold integralInputs at h
  unfold inputValues at e
  ipra_enter [hk] with [p,q] using [subst_input,subst_diagramRowValid,subst_length,subst_evaluate]
  ipra_rw [read_factor,read_bound,factor_at] using [subst_length,subst_evaluate]
  exact .andI (minor_length _ _ _ _ _) (minor_value (h.allOpen.wk.impE hk) (e.allOpen.wk.impE hk)
    (diagram_row_at _ _ _ _ p hk) (diagram_row_at _ _ _ _ q hk))

#print axioms subst_integralInputs
#print axioms subst_inputValues
#print axioms subst_bound
#print axioms subst_minorProduct
#print axioms product_length
#print axioms product_integral
#print axioms product_value

end LeanProofs.IPRA.Analysis.GaussianPolynomialFilling
