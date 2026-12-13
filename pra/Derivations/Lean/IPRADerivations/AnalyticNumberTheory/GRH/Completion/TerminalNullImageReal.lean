import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageSlot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealCanonical

/-! Take the real coordinate after multiplying each weight by an integral filling coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open RationalGaussianRealPart (realBody real_sum real_product)
open TerminalFillingPolynomialRows (rowPolynomial coefficient)
open TerminalJetChain (first first_at sum_eq)
open GaussianRationalFubini (columnBody column_entry)
open RationalFiniteFubini (column)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputs (A : PTm 1) : PTm 2 := entry (inst1 A (var 1)) (var 0)

def scales (W : PTm 2) (x : PTm 1) : PTm 2 :=
  fstT (scalar W (var 0) (inst1 x (var 1)))

theorem inputs_at (A : PTm 1) (i y : PTm n) :
    inst2 (inputs A) i y = entry (inst1 A y) i := by
  simp only [inputs,inst2,subst_entry,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem scales_at (W : PTm 2) (x : PTm 1) (i y : PTm n) :
    inst2 (scales W x) i y = fstT (scalar W i (inst1 x y)) := by
  simp only [scales,inst2,subst_fstT,subst_scalar,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem real_term (W : PTm 2) (A d r x e i : PTm n) :
    Γ ⊢[PRAAx] inst2 (realBody (terms W)) i (pairT e (data A (succ d) r x)) ≐
      multiply (fstT (scalar W i x)) (fstT (TerminalJetDivisibility.coefficient (entry A i) r d e)) := by
  have h := RationalGaussianEmbedding.canonical_axis_roundtrip _ (filling_coefficient_canonical
    (Γ := Γ) (entry A i) (succ d) r e) (realInteger_coefficient _ _ _ _).andE₂
  have read : inst2 (realBody (terms W)) i (pairT e (data A (succ d) r x)) =
      fstT (inst2 (terms W) i (pairT e (data A (succ d) r x))) := by
    simp only [inst2,realBody,subst_fstT]
  rw [read]
  exact (congrFst (term_at W A (succ d) r x e i)).eqTrans
    ((congrFst (qmul_congr (.eqRefl _) h.eqSymm)).eqTrans (real_product _ _))

#print axioms inputs_at
#print axioms scales_at
#print axioms real_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
