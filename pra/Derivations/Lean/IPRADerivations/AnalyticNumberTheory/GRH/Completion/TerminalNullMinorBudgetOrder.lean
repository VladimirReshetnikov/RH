import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentIntegral

/-! Track the sign-free valuation through Gaussian products on the
real axis. The nonzero guard is carried together with the valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalFiniteProduct (product_canonical qprod subst_qprod product_zero product_succ)
open RationalGaussianEmbedding (canonical_axis_roundtrip)

open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalPrimeValuation (value_of_representation val_prime_power)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open ValuationMul (val_congr val_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def priced (p z d : PTm n) := realNonzero z ⋏ ZT.eq (ν p (fstT z)) (ZT.ofNat d)
ipra_subst priced [subst_realNonzero,subst_value]

theorem priced_qf (p z d : PTm n) : (priced p z d).QF := ⟨Blend.realNonzero_qf _,trivial⟩

theorem priced_congr {p z t d e : PTm n} (h : Γ ⊢[PRAAx] z ≐ t) (k : Γ ⊢[PRAAx] d ≐ e)
    (a : Γ ⊢[PRAAx] priced p t e) : Γ ⊢[PRAAx] priced p z d := by
  ipra_rw [h,k] using [subst_priced]
  exact a

theorem priced_mul {p z t d e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonical t)
    (a : Γ ⊢[PRAAx] priced p z d) (b : Γ ⊢[PRAAx] priced p t e) :
    Γ ⊢[PRAAx] priced p (qmul z t) (d+e) := by
  refine .andI (Blend.realNonzero_mul hc a.andE₁ b.andE₁) ?_
  have eq := (congrFst (qmul_congr (.eqRefl z)
    (canonical_axis_roundtrip t hc b.andE₁.andE₁).eqSymm)).eqTrans
      (RationalGaussianRealPart.real_product _ _)
  ipra_rw [eq] using [subst_value]
  have h := RationalPrimeValuation.value_multiply p _ _ hp a.andE₁.andE₂ b.andE₁.andE₂
  apply ZT.derive
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_add,ZT.toZ_eq a.andE₂,ZT.toZ_eq b.andE₂]
  change _ = ZT.toZ Γ (ZT.ofNat (d+e))
  simp only [ZT.toZ_ofNat, Q.mk_add, map_add]


theorem priced_power (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] priced p (visibleNat (pw p d)) d := by
  have h := value_of_representation p (natCode (pw p d)) one (ZT.ofNat (pw p d)) hp
    (le_congr (.eqRefl _) (zabs_ofNat _).eqSymm (pw_one_le (le_trans Common.one_le_two hp.andE₁) _))
    (le_refl _) (natCode_represents _)
  have a := (val_congr p (zabs_ofNat (pw p d))).eqTrans (val_prime_power p d hp)
  have v : Γ ⊢[PRAAx] ZT.eq (⟨Valuation.val p (zabs (ZT.ofNat (pw p d))),Valuation.val p one⟩ : ZT n)
      (ZT.ofNat d) :=
    (congrAdd a (.eqRefl zero)).eqTrans (congrAdd (.eqRefl _) (val_one hp.andE₁).eqSymm)
  have b : Γ ⊢[PRAAx] ZT.eq (ν p (natCode (pw p d))) (ZT.ofNat d) := by
    apply ZT.derive
    rw [ZT.toZ_eq h.andE₂,ZT.toZ_eq v]
  have e : Γ ⊢[PRAAx] fstT (visibleNat (pw p d)) ≐ natCode (pw p d) :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
      (RationalNormalForm.normalize_well_formed _ _ (le_refl _)))
  refine .andI (.andI (RationalGaussianEmbedding.embed_axis _) ?_) ?_
  · ipra_rw [e] using [subst_nonzero]
    exact h.andE₁
  ipra_rw [e] using [subst_value]
  exact b

#print axioms priced_power
#print axioms priced_qf
#print axioms priced_congr
#print axioms priced_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
