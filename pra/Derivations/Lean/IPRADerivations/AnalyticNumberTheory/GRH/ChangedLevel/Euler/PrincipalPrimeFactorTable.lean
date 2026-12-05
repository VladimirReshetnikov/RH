import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimeFactor
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedFactorTable

/-! One shared principal Euler table over the original changed-level prime
mask. At a newly introduced prime its entry uses the literal weighted
phase at the caller's clocks. Repeated primes contribute the rational one. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrimeFactorTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack subst_pack)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_of_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans' eq_one_of_coprime_dvd)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalMetric (qsub bounded)
open GaussianDominantPairAlgebra (radius_congr radius_bounded)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr qmul_zero_left qone_canonical)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalReciprocal (qone bounded_product_one bound_congr qone_bounded bounded_negative)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_one bounded_radius_mono)
open ChangedLevelPrimeChain (level edge level_positive edge_positive edge_le_target)
open ChangedLevelPrimeChainBounds (source_divides_level)
open ChangedLevelPrimeMask (mask)
open ChangedLevelPrimeProduct (edgeFactor edge_factor_repeated edge_factor_fresh edge_factor_padding)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalSampledReciprocal (row data subst_data row_at)
open ComplexQuarticVariation (weighted_phase_bound)
open ReciprocalDivisorClock (indexed indexed_at)
open ChangedLevelPrimeWeightClock (weightClockFor subst_weightClockFor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def table (q m K p a b tp tn den : PTm n) : PTm n :=
  sequence row (succ (q*m)) (data q K p a b tp tn den)
ipra_subst table [subst_sequence,PTm.subst_succ,PTm.subst_mul,subst_data]

theorem at_prime (q m K p a b tp tn den d : PTm n) (hd : Γ ⊢[PRAAx] le d (q*m)) :
    Γ ⊢[PRAAx] entry (table q m K p a b tp tn den) d ≐ unitDirichletRow q K p d a b tp tn den :=
  (sequence_decode row (Order.lt_succ_of_le hd)).eqTrans (row_at q K p a b tp tn den d)

private def clockProgram : PTm 8 := weightClockFor (var 1) (var 2) (var 0) (var 3) (var 4) (var 5) (var 6) (var 7) zero

def clocks (Q L p a b tp tn den : PTm n) : PTm n :=
  ap2 (sumF (indexed clockProgram)) (succ Q) (pack ![L,p,a,b,tp,tn,den])

theorem subst_clocks {k : ℕ} (σ : Fin n → PTm k) (Q L p a b tp tn den : PTm n) :
    Syn.subst σ (clocks Q L p a b tp tn den) =
    clocks (Syn.subst σ Q) (Syn.subst σ L) (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ tp) (Syn.subst σ tn) (Syn.subst σ den) := by
  simp only [clocks,subst_ap2,PTm.subst_succ,subst_pack]
  apply congrArg (fun xs : Fin 7 → PTm k => ap2 (sumF (indexed clockProgram)) (succ (Syn.subst σ Q)) (pack xs))
  funext i
  fin_cases i <;> rfl

theorem pays_prime (Q L p a b tp tn den d : PTm n) (hd : Γ ⊢[PRAAx] le d Q) :
    Γ ⊢[PRAAx] le (weightClockFor L p d a b tp tn den zero) (clocks Q L p a b tp tn den) := by
  have read := indexed_at (Γ := Γ) clockProgram d ![L,p,a,b,tp,tn,den]
  have args : (Fin.cases d ![L,p,a,b,tp,tn,den] : Fin 8 → PTm n) = ![d,L,p,a,b,tp,tn,den] := by
    funext i; fin_cases i <;> rfl
  rw [args] at read
  have atRow : Γ ⊢[PRAAx] inst2 (indexed clockProgram) d (pack ![L,p,a,b,tp,tn,den]) ≐ weightClockFor L p d a b tp tn den zero := by
    simpa [clockProgram,subst_weightClockFor,Syn.subst_var] using read
  exact le_congr atRow (.eqRefl _) (term_le_sum (indexed clockProgram) (Order.lt_succ_of_le hd))

theorem row_zero (q K p a b tp tn den d : PTm n) (hp : Γ ⊢[PRAAx] prime d) (hd : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] unitDirichletRow q K p d a b tp tn den ≐ qzero := by
  have ng : Γ ⊢[PRAAx] neg (gcd d q ≐ one) := .impI
    (lt_irrefl one _ (lt_congr (.eqRefl _) (eq_one_of_coprime_dvd (prime_eq_succ_pred hp).wk Prf.hyp0 hd.wk) hp.andE₁.wk))
  exact (qmul_congr (radius_congr (eqb_of_ne ng) (.eqRefl one)) (.eqRefl _)).eqTrans (qmul_zero_left _)

/-- The prime edge uses the weight already present in the raw head at
that intermediate level. -/
theorem prime_edge (q m K p a b tp tn den i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (hp : Γ ⊢[PRAAx] prime (edge m i)) :
    let Q := level q m i
    let d := edge m i
    Γ ⊢[PRAAx] edgeFactor i q m (table q m K p a b tp tn den) ≐ qsub qone (unitDirichletRow Q K p d a b tp tn den) := by
  intro Q d
  let Z := table q m K p a b tp tn den
  have qQ := source_divides_level q m i hq hm
  refine (eq_or_ne (rem Q d) zero).orE ?_ ?_
  · let Δ := dvd d Q :: Γ
    have on : Δ ⊢[PRAAx] mask d Q ≐ one := by
      unfold mask
      rw [inst2_e]
      exact (congrMul (isP_of_prime hp.wk) (eqb_of_eq Prf.hyp0)).eqTrans (one_mul one)
    have zero := row_zero Q K p a b tp tn den d hp.wk (Prf.hyp0 : Δ ⊢[PRAAx] _)
    exact (edge_factor_repeated i q m Z on).eqTrans ((qsub_congr (.eqRefl _) zero).eqTrans (qsub_zero_right _ qone_canonical)).eqSymm
  · let Δ := neg (dvd d Q) :: Γ
    have fresh : Δ ⊢[PRAAx] neg (dvd d Q) := Prf.hyp0
    have sourceFresh : Δ ⊢[PRAAx] neg (dvd d q) := .impI (fresh.wk.impE
      (dvd_trans' (prime_eq_succ_pred hp).wk.wk (Common.pos_of_one_le hq).wk.wk Prf.hyp0 qQ.wk.wk))
    have off : Δ ⊢[PRAAx] mask d Q ≐ zero := by unfold mask; rw [inst2_e]; exact mul_eq_zero_of_right (eqb_of_ne fresh)
    have maskEq := (eqb_of_eq (gcd_prime hp.wk sourceFresh)).eqTrans (eqb_of_eq (gcd_prime hp.wk fresh)).eqSymm
    have same : Δ ⊢[PRAAx] unitDirichletRow q K p d a b tp tn den ≐ unitDirichletRow Q K p d a b tp tn den :=
      qmul_congr (radius_congr maskEq (.eqRefl one)) (.eqRefl _)
    exact (edge_factor_fresh i q m Z hp.wk off).eqTrans (qsub_congr (.eqRefl _)
      ((at_prime q m K p a b tp tn den d (edge_le_target q m i hq hm).wk).eqTrans same))

theorem factor_bound (q K p a b tp tn den d : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (qsub qone (unitDirichletRow q K p d a b tp tn den)) (num 4) one := by
  have phase := bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (mul_le_mul_left (num 3) (rw_le K a b d)))
    (weighted_phase_bound K p a b tp tn den d (.andI hd hn))
  have hunit := bounded_radius_mono_one (Γ := Γ) (Common.eqb_le_one (gcd d q) one) (radius_bounded _ _ (le_refl one))
  have val := bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one hunit phase)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (bounded_sum_one qone_bounded (bounded_negative _ _ _ (le_refl one) val))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrimeFactorTable
