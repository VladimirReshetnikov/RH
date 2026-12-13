import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTransformSeed

/-! On a retained variable seed the decoded weight is exactly the
assigned coordinate. When d is zero the variable lies above the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianTranslatedNonconstant (recode)
open RationalGaussianEmbedding (embed embed_canonical)
open TerminalFillingKronecker (label_counts_total_degree label_power_sum_as_substitution)
open MonomialValue (letter_range letter_power)
open MinorSubst (linearApply linearForm linear_apply_at powerVector power_vector_at)
open GaussianRationalReciprocal (power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weight_variable (w d U i : PTm n) (hi : Γ ⊢[PRAAx] lt i U)
    (h : Γ ⊢[PRAAx] lt (powerIndex d U i) (cutoff d U)) :
    Γ ⊢[PRAAx] weight d U w (powerIndex d U i) ≐ recode (entry w i) := by
  have r := letter_range i U hi
  have eq := variable_mark d U i hi
  have hd := le_congr (label_counts_total_degree _ _ _ _ r) (.eqRefl _)
    (marked_degree_bound _ _ _ (lt_congr eq.eqSymm (.eqRefl _) h))
  have addr := (divide_index eq h).andE₂.eqTrans
    ((label_power_sum_as_substitution _ _ _ _ r).eqSymm.eqTrans (letter_power _ _))
  exact (MonomialValue.monomial_congr addr).eqTrans (MonomialValue.monomial_at _ _ _ _ (Common.succ_le_succ hd) hi)

theorem weighted_scalar_seed (c N d U w : PTm n) :
    Γ ⊢[PRAAx] weightedEntries (seed c zero N) (gaussianSeed (embed c) zero N) N d U w := by
  refine weighted_seed _ _ _ _ _ _ _ (.impI ?_)
  exact (qmul_congr (weight_zero _ _ _) (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (embed_canonical _)))

theorem weighted_variable_seed (c N d U w i a : PTm n) (hi : Γ ⊢[PRAAx] lt i U)
    (eq : Γ ⊢[PRAAx] entry w i ≐ a) :
    let j := powerIndex d U i
    Γ ⊢[PRAAx] weightedEntries (seed c j N) (gaussianSeed (qmul (embed c) a) j N) N d U w := by
  refine weighted_seed _ _ _ _ _ _ _ (.impI ?_)
  refine (qmul_congr (weight_variable _ _ _ _ hi.wk Prf.hyp0) (.eqRefl _)).eqTrans ?_
  exact (qmul_recode_left _ _).eqTrans ((qmul_commutative _ _).eqTrans
    (qmul_congr (.eqRefl _) eq.wk))

theorem weighted_linear_seed (c N d U M w m i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    let j := powerIndex d U i
    Γ ⊢[PRAAx] weightedEntries (seed c j N)
      (gaussianSeed (qmul (embed c) (linearForm M w m i)) j N) N d U (linearApply M w m U) :=
  weighted_variable_seed _ _ _ _ _ _ _ hi (linear_apply_at _ _ _ _ _ hi)

theorem weighted_power_seed (c N d U z i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    let j := powerIndex d U i
    Γ ⊢[PRAAx] weightedEntries (seed c j N)
      (gaussianSeed (qmul (embed c) (power z (pw (succ d) i))) j N) N d U (powerVector (succ d) z U) :=
  weighted_variable_seed _ _ _ _ _ _ _ hi (power_vector_at _ _ _ _ hi)

#print axioms weight_variable
#print axioms weighted_scalar_seed
#print axioms weighted_variable_seed
#print axioms weighted_linear_seed
#print axioms weighted_power_seed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
