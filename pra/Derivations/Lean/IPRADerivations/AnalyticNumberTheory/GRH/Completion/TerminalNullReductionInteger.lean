import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected

/-! A signed divisibility test implies agreement of the normalized rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_integer (a : ZT n) :
    Γ ⊢[PRAAx] normalize a one ≐ integerCode a := by
  apply normalize_integer _ _ _ (le_refl _)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one,_root_.one_mul]

theorem agree_integers (p k : PTm n) (a b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] dvd (pw p k) (zabs (a-b))) :
    Γ ⊢[PRAAx] agreesAt p k (normalize a one) (normalize b one) := by
  have r := RationalRepresentations.represents_add _ _ _ _ _ _
    (normalize_preserves_value (Γ := Γ) a one (le_refl one))
    (RationalRepresentations.represents_negative _ _ _ (normalize_preserves_value b one (le_refl one)))
  refine sDivisible_of_represents hp (RationalArithmetic.add_guard _ _)
    (Common.one_le_mul _ _ (le_refl one) (le_refl one)) ?_ (dvd_congr (zabs_congr ?_) h) r
  · ipra_rw [one_mul]
    exact ValuationMul.not_dvd_one hp.andE₁
  · simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat,Q.mk_one,map_one]
    ring

#print axioms normalized_integer
#print axioms agree_integers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
