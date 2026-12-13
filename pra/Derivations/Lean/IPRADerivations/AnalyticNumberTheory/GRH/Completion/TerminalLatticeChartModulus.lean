import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartLoss

/-! Apply the finite Gauss criterion to the actual recovered modulus.
The recurrence is read in ascending order, the coefficients in storage
are descending. Multiplication by one normalizes a raw solver entry. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalGaussianEmbedding (embed embed_congr embed_zero embed_one scalarZero scalarOne)
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open TerminalTraceRecovery (trace subst_trace hankel subst_hankel nonsingular subst_nonsingular modulus subst_modulus)
open TerminalLatticeDescent (hankel_rank hankel_integral loss subst_loss)
open RationalDeterminantPrimeIntegral (integral integral_sum integralTerms integral_multiply)
local notation "vp" => RationalPrimeValuation.value
local notation "prod" => RationalArithmetic.multiply
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open RationalArithmetic (select select_zero select_one multiply_guard)
open TerminalWeightedLocal (weighted coefficients)
open TerminalLocalIndex (discrete)
open private one_value from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

def relation (T m j : PTm n) :=
  select (eqb j m) (entry (modulus T m) (slot m j)) scalarOne

def monicBody : PTm 2 := relation (fstT (var 1)) (sndT (var 1)) (var 0)

ipra_subst relation

theorem relation_at (T m j : PTm n) :
    Γ ⊢[PRAAx] inst2 monicBody j (pairT T m) ≐ relation T m j := by
  ipra_eval [monicBody]

theorem top_at (T m : PTm n) :
    Γ ⊢[PRAAx] inst2 monicBody m (pairT T m) ≐ scalarOne :=
  (relation_at _ _ _).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

theorem lower_at (T m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] inst2 monicBody (slot m i) (pairT T m) ≐ entry (modulus T m) i :=
  (relation_at _ _ _).eqTrans ((select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt (slot_range _ _ hi)))).eqTrans
    (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl _) (slot_complement _ _ hi)))

theorem normalized (p m j z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] nonzero z ⟶ zle (tilt m zero m (vp p scalarOne)) (tilt m zero j (vp p z))) :
    Γ ⊢[PRAAx] weighted p scalarOne z := by
  apply TerminalIndexedValuation.integral_of_nonnegative _ _ hp (multiply_guard _ _)
  ipra_enter [hn] with [hp,h]
  have hz := (TerminalIndexedFactors.factors _ _ hn).andE₂
  have u := h.impE hz
  unfold tilt at u
  have b := discrete (vp p scalarOne) (vp p z) m (by ipra_zle zsl u + sl (zero_le j))
  have c := RationalPrimeValuation.value_multiply p scalarOne z hp (one_value p hp).andE₁ hz
  ipra_zle zsl b with ZT.toZ_eq c.andE₂ + ZT.toZ_eq (one_value p hp).andE₂ + ZT.toZ_eq (one_value p hp).andE₂

theorem modulus_integral (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (he : Γ ⊢[PRAAx] succ (pred m) ≐ m) (h : Γ ⊢[PRAAx] nonsingular T m)
    (ann : Γ ⊢[PRAAx] annihilates monicBody response m (loss p (hankel T m) m) (pairT T m)) :
    Γ ⊢[PRAAx] coefficients p scalarOne (modulus T m) m := by
  have hm : Γ ⊢[PRAAx] nonzero (inst2 monicBody m (pairT T m)) := by
    ipra_rw [top_at T m]
    exact (one_value _ hp).andE₁
  have g := gauss _ _ _ _ _ _ _ hp he hm (trace_impulse _ _ _ hp (le_congr he.eqSymm (.eqRefl _) (le_refl m)) h) ann
  unfold coefficients
  ipra_enter [hi] with [hp,g] using [Fermat.subst_prime,subst_least,subst_modulus,TerminalWeightedLocal.subst_weighted]
  ipra_scope i sh Δ shifting [T,m]
  ipra_rw [← lower_at T' m' i hi] using [TerminalWeightedLocal.subst_weighted]
  apply normalized _ m' (slot m' i) _ hp
  ipra_specialize g at (slot m' i) as a using [least,subst_zle,subst_tilt,RationalPrimeValuation.subst_value,
    subst_inst2,subst_nonzero]
  have v := a.impE (le_of_lt (slot_range _ _ hi))
  ipra_rw [top_at T' m'] at v
  exact v

#print axioms normalized
#print axioms modulus_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
