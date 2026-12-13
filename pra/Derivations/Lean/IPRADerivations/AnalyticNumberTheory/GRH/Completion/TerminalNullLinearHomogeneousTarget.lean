import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousCompare

/-! Read the real part as the literal entry of the rational product
buffer. The rational convolution already returns normalized coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open RationalGaussianEmbedding (embed)
open RationalPolynomialPowers (power)
open RationalPolynomialProductGaussianEmbedding (product product_lookup coefficient_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem order_real_part (V Y E i h : PTm n) (hi : Γ ⊢[PRAAx] le i E) :
    Γ ⊢[PRAAx] fstT (embed (orderCoefficient V Y E i h)) ≐
      entry (product V (power Y E h) E (h*E)) i :=
  (fst_pair _ _).eqTrans ((RationalNormalForm.normalize_fixed_point _
    (coefficient_well_formed _ _ _ _ _)).eqTrans (product_lookup _ _ _ _ _
      (le_trans hi (le_add_right _ _))).eqSymm)

theorem order_match_of_parts (M m N U W A B h d J V Y E i : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) (di : Γ ⊢[PRAAx] digitTotal (succ d) U i ≐ d)
    (bound : Γ ⊢[PRAAx] le i E)
    (agree : Γ ⊢[PRAAx] sameOrderPart M m N U W A B h d J V Y E) :
    let T := pw (succ d) U
    let P := orderImage M m N d T W A B h J
    Γ ⊢[PRAAx] fstT (exponentCoefficient P (d*T) i) ≐
      entry (product V (power Y E h) E (h*E)) i :=
  (congrFst (order_image_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ range hi di agree)).eqTrans
    (order_real_part _ _ _ _ _ bound)

#print axioms order_real_part
#print axioms order_match_of_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
