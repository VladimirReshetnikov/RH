import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentIntegral

/-! At a supported column the inverse subtracts exactly the valuation
of the shared fraction. Thus prices can be read on the original
polynomial coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply value_of_representation subst_value)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
open Valuation (val)
open ValuationMul (val_one val_congr)
local notation "ν" => RationalPrimeValuation.value
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_inverse_value (p c f : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] multiply c f ≐ scalarOne) :
    Γ ⊢[PRAAx] ZT.eq (ν p c + ν p f) (ZT.ofNat zero) := by
  have h : Γ ⊢[PRAAx] nonzero (multiply c f) ⋏
      ZT.eq (ν p (multiply c f)) (⟨val p (zabs (ZT.ofNat one)),val p one⟩ : ZT n) := by
    ipra_rw [inv] using [subst_nonzero,subst_value]
    exact value_of_representation p _ _ _ hp
      (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one)) (le_refl _)
      (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one))
  have pair := TerminalIndexedFactors.factors c f h.andE₁
  have prod := value_multiply p c f hp pair.andE₁ pair.andE₂
  have e : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat one)),val p one⟩ : ZT n) (ZT.ofNat zero) :=
    (congrAdd ((val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)) (.eqRefl zero)).eqTrans
      (congrAdd (.eqRefl _) (val_one hp.andE₁).eqSymm)
  apply ZT.derive
  rw [← ZT.toZ_eq prod.andE₂,ZT.toZ_eq h.andE₂,ZT.toZ_eq e]

def cellPrice (p u y r f : PTm n) :=
  nonzero y ⟶ zle (ν p r + ν p f) (ZT.ofNat u + ν p y)
ipra_subst cellPrice [subst_nonzero,subst_value]

theorem cell_price_covers (p u y r f c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (inv : Γ ⊢[PRAAx] multiply c f ≐ scalarOne)
    (h : Γ ⊢[PRAAx] cellPrice p u y r f) :
    Γ ⊢[PRAAx] Blend.covers p u (multiply c y) r := by
  unfold Blend.covers
  ipra_enter [nz] with [hp,inv,h]
  have factors := TerminalIndexedFactors.factors c y nz
  have e := sample_inverse_value _ _ _ hp inv
  have prod := value_multiply p c y hp factors.andE₁ factors.andE₂
  refine zle_congr ?_ ?_ (zle_add (h.impE factors.andE₂) (zle_refl (ν p c)))
  · have z := ZT.toZ_eq e
    simp only [ZT.toZ_add,ZT.toZ_ofNat,Q.mk_zero] at z
    rw [ZT.toZ_add,ZT.toZ_add,_root_.add_assoc,_root_.add_comm (ZT.toZ _ (ν p f)),z]
    simp
  · rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq prod.andE₂,ZT.toZ_add]
    ring

#print axioms sample_inverse_value
#print axioms cell_price_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
