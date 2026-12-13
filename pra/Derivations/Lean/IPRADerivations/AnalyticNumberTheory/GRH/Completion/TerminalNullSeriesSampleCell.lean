import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleRecord

/-! Evaluate a live sample cell with rational quotients. The
exponential scalar and the final power fraction are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalGaussianEmbedding (scalarOne)
open TerminalFillingKronecker (totalDegree)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero)
open Primes (prime)
open TerminalJetExponential (coefficients)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ratio_pack_term (p W D I J G Z C U M u x i b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] ratioFactors p W D I G Z C U M u x i) :
    let v := seriesPack p W D I J G Z C U i b
    Γ ⊢[PRAAx] powerTerm p W D v ≐ multiply (TerminalJetExponential.scalar p D I i)
        (multiply b (pickProduct lastRows M i u x)) := by
  intro v
  have h := ratio_prefix _ _ _ _ _ _ _ _ _ _ _ _ hf
  refine (pack_term _ _ _ _ _ _ _ _ _).eqTrans ((multiply_congr (.eqRefl _)
    (series_power_fraction _ _ _ _ _ _ _ _ _ hp hW hD h.andE₁)).eqTrans ?_)
  exact (series_scalar_reorder _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (multiply_congr (.eqRefl _) h.andE₂.eqSymm))

def cellRatios (p V D I N A J B m R k i t Y : PTm n) :=
  let M := xiChoices p N J m
  ratioFactors p V D I (fstT (fstT Y)) (sndT (fstT Y)) (fstT (sndT Y)) (sndT (sndT Y))
    M (cellWord M R i t) (cellWalk p N A J B m R k i t) i
ipra_subst cellRatios

theorem ratio_live_term (p V D I W N A J B m R k r i t Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N)) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero))
    (hf : Γ ⊢[PRAAx] cellRatios p V D I N A J B m R k i t Y) :
    let v := livePack p V D I W N A J B m R k i t Y
    Γ ⊢[PRAAx] xiCell p D I W N A J B m R k r i t ≐ powerTerm p V D v := by
  intro v
  have split := (xi_cell_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ha hw hk h).andE₂.andE₂
  have e := ratio_pack_term p V D I (cellIndices p N J m R i t)
    (fstT (fstT Y)) (sndT (fstT Y)) (fstT (sndT Y)) (sndT (sndT Y))
    (xiChoices p N J m) (cellWord (xiChoices p N J m) R i t) (cellWalk p N A J B m R k i t) i
    (cellScale (xiChoices p N J m) W R i t (cellWalk p N A J B m R k i t)) hp hV hD hf
  exact split.andE₂.eqTrans e.eqSymm

#print axioms ratio_pack_term
#print axioms ratio_live_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
