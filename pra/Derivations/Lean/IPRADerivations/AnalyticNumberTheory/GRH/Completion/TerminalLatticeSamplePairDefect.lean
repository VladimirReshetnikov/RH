import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossRemainder

/-! Retain the discarded quotient of P(C) by F. At any sample
the evaluation defect of the new scalar is exactly F times this
quotient. Its Horner bound gives a grid demand independent of
the chosen label and of all sample denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono distance_congr)
open GaussianRationalHorner (evaluate qmul qadd qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalMonicReduction (reducedQuotient reduction_evaluation evaluate_congr)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open RationalPolynomialGaussianEmbedding (coefficients_length)
open TerminalEulerQuotient (original)
open TerminalGeneratorReadback (value subst_value)
open TerminalLatticeSource (observed radius observed_data refined_roots)
open TerminalLatticeMixed (rootTests)
open TerminalGeneratorHankel (images)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (F C P m : PTm n) :=
  let d := pred m*m
  reducedQuotient (original F m) (coeffs (compose P C (pred m) m) (succ d)) m d

def loss (F C P m : PTm n) :=
  let A := quotient F C P m
  GaussianRationalVariableHornerBudget.size A (radius F m) (length A)

def root (F m u i : PTm n) := entry (observed F m u) i

ipra_subst quotient [TerminalEulerQuotient.subst_original,subst_compose,subst_coeffs]
ipra_subst loss
ipra_subst root

theorem division (F C P m z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] value P m (value C m z) ≐ qadd (value (partner F C P m) m z)
      (qmul (evaluate (original F m) z) (evaluate (quotient F C P m) z)) := by
  have cv : Γ ⊢[PRAAx] value C m z ≐ value C (succ (pred m)) z :=
    evaluate_congr (RationalPolynomialDeterminantTermsGaussianEmbedding.coefficients_congr
      (.eqRefl _) (RationalIntegerNormalization.positive_form hm)) (.eqRefl _)
  have e := substitution (Γ := Γ) P C (pred m) m z
  refine (evaluate_congr (.eqRefl _) cv).eqTrans (e.eqSymm.eqTrans ?_)
  exact (reduction_evaluation _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _)
    (coefficients_length _ _)).eqTrans ((qadd_commutative _ _).eqTrans
      (qadd_congr (evaluate_congr (reduce_coeffs _ _ _ _ hm).eqSymm (.eqRefl _)) (.eqRefl _)))

theorem root_bounds (F m u i D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le D u) :
    Γ ⊢[PRAAx] bounded (root F m u i) (radius F m) one ⋏
      bounded (evaluate (original F m) (root F m u i)) one D := by
  have hm := le_trans (Common.one_le_succ _) hi
  have a := (observed_data F m u hm rank).andE₂.andE₁
  have b := refined_roots F m u D hm rank hd hu
  ipra_specialize a at i as z with [hi] using [images]
  ipra_specialize b at i as e with [hi] using [rootTests]
  exact .andI z (bound_congr (TerminalLatticeSource.discrepancy _ _ _) (.eqRefl _) (.eqRefl _) e)

theorem defect (F C P m u i D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (succ (loss F C P m)*D) u) :
    let z := root F m u i
    Γ ⊢[PRAAx] distanceBounded (value (partner F C P m) m z) (value P m (value C m z)) one D := by
  intro z
  have hm := le_trans (Common.one_le_succ _) hi
  have h := Common.one_le_mul _ _ (Common.one_le_succ (loss F C P m)) hd
  have p := root_bounds _ _ _ _ _ hi rank h hu
  have b := bounded_product_one_right h p.andE₂ (TerminalCrossRemainder.horner (quotient F C P m) _ z p.andE₁)
  apply distance_symmetric _ _ _ _ hd
  refine distance_congr (division F C P m z hm).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  have c := bound_congr (qadd_sub_cancel (value (partner F C P m) m z) _ (qmul_canonical _ _)).eqSymm
    (one_mul _) (.eqRefl _) b
  exact distance_radius_mono _ _ (loss F C P m) _ _ _ h hd (by ipra_le sl (zero_le D)) c

#print axioms division
#print axioms root_bounds
#print axioms defect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
