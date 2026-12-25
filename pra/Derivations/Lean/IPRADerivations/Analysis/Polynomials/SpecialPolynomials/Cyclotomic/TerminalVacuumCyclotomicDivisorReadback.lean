import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicCompositeStage
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicFactor

/-! Exact local readbacks for the stored proper-divisor product.
The selected step takes the computed cyclotomic list at its literal
index, and each omitted index leaves the accumulator unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicDivisorReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open CyclotomicCompositeDivides (lead_congr)
open CyclotomicCompositeStage (stage stage_positive subst_stage)
open CyclotomicCompositeValues (degreeOf monicOf productOf product_lead product_value phi_positive)
open CyclotomicProgramDivisorProduct (stage_zero stage_succ)
open CyclotomicProgramTable (table cyclotomicList table_entry subst_cyclotomicList)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup evaluate_congr)
open GaussianRationalReciprocal (qone)
open RationalGaussianEmbedding (embed scalarOne)
open TerminalVacuumCyclotomicFactor (factor cofactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leadingOne (S : PTm n) : Fm PTm n := embed (entry S zero) ≐ qone

def value (k j z : PTm n) := evaluate (monicOf (stage k j)) z

ipra_subst leadingOne
ipra_subst value [subst_stage,CyclotomicCompositeValues.subst_monicOf,GaussianRationalHorner.subst_evaluate]

theorem initial (k z : PTm n) :
    Γ ⊢[PRAAx] leadingOne (stage k zero) ⋏ value k zero z ≐ qone := by
  have read := stage_zero (Γ := Γ) (table k) (succ k)
  have stored : Γ ⊢[PRAAx] embed (entry (stage k zero) zero) ≐ qone :=
    (RationalGaussianEmbedding.embed_congr ((entry_congr read (.eqRefl _)).eqTrans (singleton_lookup _))).eqTrans
      RationalGaussianEmbedding.embed_one
  have len := (congrFst read).eqTrans (singleton_length _)
  exact .andI stored (TerminalVacuumCyclotomicFactor.constant_monic _ _ z
    ((congrPred len).eqTrans (pred_succ zero)))

/-- Index zero stays outside the proper-divisor product. -/
theorem skip_zero (k j : PTm n) (hj : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] stage k (succ j) ≐ stage k j :=
  (stage_succ _ _ _).eqTrans (RationalArithmetic.select_zero _ _ _ ((Common.congrSg hj).eqTrans Signum.sg_zero))

/-- A positive index with nonzero remainder stays outside the product. -/
theorem skip_nondivisor (k j : PTm n) (hj : Γ ⊢[PRAAx] le one j) (hr : Γ ⊢[PRAAx] le one (rem (succ k) j)) :
    Γ ⊢[PRAAx] stage k (succ j) ≐ stage k j :=
  (stage_succ _ _ _).eqTrans (CyclotomicCompositeDivides.step_keep _ _ _ _
    ((Common.congrSg (Common.pos_of_one_le hj)).eqTrans (Signum.sg_succ _))
    ((Common.congrSg (Common.pos_of_one_le hr)).eqTrans (Signum.sg_succ _)))

/-- Each selected stage uses the stored cyclotomic list at that index. -/
theorem take (k j : PTm n) (hj : Γ ⊢[PRAAx] le one j) (small : Γ ⊢[PRAAx] lt j (succ k))
    (hr : Γ ⊢[PRAAx] rem (succ k) j ≐ zero) :
    Γ ⊢[PRAAx] stage k (succ j) ≐ productOf (stage k j) (cyclotomicList j) := by
  let S := stage k j
  have mapped := table_entry k j ((succ_monus_succ _ _).eqSymm.eqTrans small)
  have shift : Γ ⊢[PRAAx] productOf S (entry (table k) j) ≐ productOf S (cyclotomicList j) := by
    ipra_congr (productOf (var 0) (var 1) : PTm 2)
      with [.eqRefl S,mapped] using [CyclotomicCompositeValues.subst_productOf]
  exact (stage_succ _ _ _).eqTrans ((RationalArithmetic.select_one _ _ _
    ((Common.congrSg (Common.pos_of_one_le hj)).eqTrans (Signum.sg_succ _))).eqTrans
    ((RationalArithmetic.select_zero _ _ _ ((Common.congrSg hr).eqTrans Signum.sg_zero)).eqTrans shift))

theorem value_congr (k i j z : PTm n) (hs : Γ ⊢[PRAAx] stage k i ≐ stage k j) :
    Γ ⊢[PRAAx] value k i z ≐ value k j z :=
  evaluate_congr (CyclotomicCompositeDivides.monic_congr hs) (.eqRefl _)

/-- At a selected index the literal monic evaluations multiply, and
the leading one is preserved in the actual program. -/
theorem multiply (k j z : PTm n) (hj : Γ ⊢[PRAAx] le one j) (small : Γ ⊢[PRAAx] lt j (succ k))
    (hr : Γ ⊢[PRAAx] rem (succ k) j ≐ zero)
    (old : Γ ⊢[PRAAx] leadingOne (stage k j)) (next : Γ ⊢[PRAAx] leadingOne (cyclotomicList j)) :
    Γ ⊢[PRAAx] leadingOne (stage k (succ j)) ⋏
      value k (succ j) z ≐ qmul (value k j z) (factor (pred j) z) := by
  let S := stage k j
  let C := cyclotomicList j
  have read := take k j hj small hr
  have factorRead : Γ ⊢[PRAAx] evaluate (monicOf C) z ≐ factor (pred j) z := by
    have listRead : Γ ⊢[PRAAx] C ≐ cyclotomicList (succ (pred j)) := by
      ipra_congr (cyclotomicList (var 0) : PTm 1) with [Common.pos_of_one_le hj] using [subst_cyclotomicList]
    exact evaluate_congr (CyclotomicCompositeDivides.monic_congr listRead) (.eqRefl z)
  have product := product_value S C z (stage_positive k j (le_of_lt small)) (phi_positive j) old next
  exact .andI (lead_congr read.eqSymm (product_lead S C old next))
    ((evaluate_congr (CyclotomicCompositeDivides.monic_congr read) (.eqRefl z)).eqTrans
      (product.eqTrans (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) factorRead)))

/-- The final lower-bound state reads exactly the cofactor used by the
residual theorem. -/
theorem final (k z : PTm n) : value k (succ k) z = cofactor k z := rfl

#print axioms initial
#print axioms multiply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicDivisorReadback
