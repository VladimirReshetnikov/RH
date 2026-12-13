import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMonic

/-! Read the monic root test on the original coefficients, even when the quotient uses recoded coefficients. The two factors are read as flat lists of rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open RationalGaussianEmbedding (embed_congr embed_recode)
open RationalMonicSplitProduct (productRemainder)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup subst_coefficients)
open TerminalCrossScalar (rows)
open TerminalEulerQuotient (original)
open TerminalGeneratorMonic (evaluation)
open TerminalLatticeCyclic (normalized normalized_at subst_normalized)
open TerminalLatticeSample.Pairing (strip strip_coeffs)
open TerminalQuotientKernel (zeroAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unchanged (P m z : PTm n) :
    Γ ⊢[PRAAx] evaluate (original (normalized P m) m) z ≐ evaluate (original P m) z := by
  have h : Γ ⊢[PRAAx] coefficients (normalized P m) m ≐ coefficients P m := by
    apply sequences_equal_of_entries
    ipra_enter [hi] using [subst_coefficients,subst_normalized]
    exact (coefficient_lookup _ _ _ hi).eqTrans ((embed_congr (normalized_at _ _ _ hi)).eqTrans
      ((embed_recode _).eqTrans (coefficient_lookup _ _ _ hi).eqSymm))
  exact (evaluation _ _ _).eqTrans ((qadd_congr (evaluate_congr h (.eqRefl z)) (.eqRefl _)).eqTrans
    (evaluation P m z).eqSymm)

theorem detect_original (P G H m R z S T D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le one T)
    (hd : Γ ⊢[PRAAx] lt (cost (normalized P m) G H m R * (S*T)) D)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (hf : Γ ⊢[PRAAx] bounded (evaluate (original P m) z) one D)
    (hg : Γ ⊢[PRAAx] lower (TerminalGeneratorReadback.value (strip G m) m z) one S)
    (hh : Γ ⊢[PRAAx] lower (TerminalGeneratorReadback.value (strip H m) m z) one T) :
    Γ ⊢[PRAAx] neg (zeroAt (productRemainder (rows (normalized P m) m) G H m) m) :=
  detect _ _ _ _ _ _ _ _ _ hm hs ht hd hz
    (bound_congr (unchanged _ _ _).eqSymm (.eqRefl _) (.eqRefl _) hf)
    (lower_congr (evaluate_congr (strip_coeffs G m) (.eqRefl z)) (.eqRefl _) (.eqRefl _) hg)
    (lower_congr (evaluate_congr (strip_coeffs H m) (.eqRefl z)) (.eqRefl _) (.eqRefl _) hh)

#print axioms unchanged
#print axioms detect_original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
