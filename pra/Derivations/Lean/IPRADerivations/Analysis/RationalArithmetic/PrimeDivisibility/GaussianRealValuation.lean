import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRealProducts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.SumLemmas

/-! On the real axis a prime power has its exponent as valuation.
An independent table of natural valuations can be summed along a Gaussian product.
The split version handles two such tables, possibly with different parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.GaussianRealValuation

open_ipra
open LeanProofs.IPRA.PairedSum (mixB mix_at sum_mix)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (subst_nonzero subst_value value_ratio)
open GaussianRealProducts (realNonzero subst_realNonzero realNonzero_qf realNonzero_mul fst_mul_of_axis fst_visible)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalFiniteProduct (product_canonical qprod subst_qprod product_zero product_succ)
open GaussianNatural (visibleNat visible_congr)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

def priced (p z d : PTm n) := realNonzero z ⋏ ZT.eq (ν p (fstT z)) (ZT.ofNat d)
ipra_subst priced [subst_realNonzero,subst_value]

theorem priced_qf (p z d : PTm n) : (priced p z d).QF := ⟨realNonzero_qf _,trivial⟩

theorem priced_congr {p z t d e : PTm n} (h : Γ ⊢[PRAAx] z ≐ t) (k : Γ ⊢[PRAAx] d ≐ e)
    (a : Γ ⊢[PRAAx] priced p t e) : Γ ⊢[PRAAx] priced p z d := by
  ipra_rw [h,k] using [subst_priced]
  exact a

theorem priced_mul {p z t d e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonical t)
    (a : Γ ⊢[PRAAx] priced p z d) (b : Γ ⊢[PRAAx] priced p t e) :
    Γ ⊢[PRAAx] priced p (qmul z t) (d+e) := by
  refine .andI (realNonzero_mul hc a.andE₁ b.andE₁) ?_
  ipra_rw [fst_mul_of_axis z t hc b.andE₁.andE₁] using [subst_value]
  have h := RationalPrimeValuation.value_multiply p _ _ hp a.andE₁.andE₂ b.andE₁.andE₂
  apply ZT.derive
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_add,ZT.toZ_eq a.andE₂,ZT.toZ_eq b.andE₂]
  change _ = ZT.toZ Γ (ZT.ofNat (d+e))
  simp only [ZT.toZ_ofNat, Q.mk_add, map_add]

theorem priced_power (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] priced p (visibleNat (pw p d)) d := by
  have h := value_ratio p d zero hp
  unfold RationalPrimeValuation.ratio at h
  ipra_rw [pw_zero p] at h using [RationalIntegerNormalization.subst_normalize,subst_nonzero,subst_value]
  refine .andI (.andI (RationalGaussianEmbedding.embed_axis _) ?_) ?_
  · ipra_rw [fst_visible] using [subst_nonzero]
    exact h.andE₁
  ipra_rw [fst_visible] using [subst_value]
  exact h.andE₂

theorem priced_one (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] priced p qone zero := by
  refine priced_congr ?_ (.eqRefl _) (priced_power p zero hp)
  exact RationalGaussianEmbedding.embed_one.eqSymm.eqTrans (visible_congr (pw_zero p).eqSymm)

theorem priced_product (A B : PTm 2) (p N y t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      priced (Syn.shift p) (inst2 A (var 0) (Syn.shift y)) (inst2 B (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] priced p (qprod A N y) (ap2 (sumF B) N t) := by
  ipra_induct_upto N (priced_qf _ _ _) using [subst_priced,subst_qprod]
  · exact priced_congr (product_zero _ _) (sum_zero _ _) (priced_one _ hp)
  · ipra_step [ih,hi] with [hp] using [Fermat.subst_prime,subst_priced,subst_qprod]
    refine priced_congr ((product_succ _ _ _).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative _ _))
      ((sum_succ' _ _ _).eqTrans (add_comm _ _)) ?_
    exact priced_mul hp (product_canonical _ _ _) (h.allOpen.wk.wk.impE hi) ih

theorem split_product (A B C : PTm 2) (p N y t w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      priced (Syn.shift p) (inst2 A (var 0) (Syn.shift y))
        (inst2 B (var 0) (Syn.shift t) + inst2 C (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] priced p (qprod A N y) (ap2 (sumF B) N t + ap2 (sumF C) N w) := by
  refine priced_congr (.eqRefl _) (sum_mix B C N t w).eqSymm
    (priced_product A (mixB B C) p N y (pairT t w) hp ?_)
  ipra_enter [hi]
  exact priced_congr (.eqRefl _) (mix_at B C _ _ _) (h.allOpen.wk.impE hi)

variable {M : PRAModel} {x : M.V}

theorem product_in_model (A B : PTm 2) (p N y t : PTm 1)
    (hp : prime p ∈ theory M x)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → priced p (inst2 A i y) (inst2 B i t) ∈ theory M x) :
    priced p (qprod A N y) (ap2 (sumF B) N t) ∈ theory M x := by
  have f : Fm.all (lt (var 0) (Syn.shift N) ⟶
      priced (Syn.shift p) (inst2 A (var 0) (Syn.shift y)) (inst2 B (var 0) (Syn.shift t)))
      ∈ theory M x := by
    refine bounded M x _ (priced_qf _ _ _) N ?_
    simpa only [subst_priced, subst_inst2, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h
  exact of_derivation (ipra_uses [hp, f]) (priced_product A B p N y t Prf.hyp0 Prf.hyp1)

theorem split_in_model (A B C : PTm 2) (p N y t w : PTm 1)
    (hp : prime p ∈ theory M x)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      priced p (inst2 A i y) (inst2 B i t + inst2 C i w) ∈ theory M x) :
    priced p (qprod A N y) (ap2 (sumF B) N t + ap2 (sumF C) N w) ∈ theory M x := by
  have prod := product_in_model A (mixB B C) p N y (pairT t w) hp fun i hi =>
    of_derivation (ipra_uses [h i hi]) (priced_congr (.eqRefl _) (mix_at B C i t w) Prf.hyp0)
  exact of_derivation (ipra_uses [prod])
    (priced_congr (.eqRefl _) (sum_mix B C N t w).eqSymm Prf.hyp0)

#print axioms priced_power
#print axioms priced_qf
#print axioms priced_congr
#print axioms priced_mul
#print axioms priced_one
#print axioms priced_product
#print axioms product_in_model
#print axioms split_product
#print axioms split_in_model

end LeanProofs.IPRA.Analysis.GaussianRealValuation
