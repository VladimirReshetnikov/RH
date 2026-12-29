import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveSeedPeriod
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerEvaluationFactors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorEigenrow
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplitGenerator

/-! # Normalized rows at every precision for tensor products of trace orders

A primitive root of the product order gives a root for each factor
by taking a power. The normalized rows can therefore be built without
any coprimality assumption on the two orders. For a split prime the
initial root comes from the primitive seed modulo that prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primitivePeriod primitive_period_congr
  primitive_period_stride primitive_seed_period)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalMatrixAlgebra (matEq_symm matMul_congr_right)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalMatrixValuation (actsLeft_congr actsLeft_id eqAt transAt)
open RationalSplitColumn (unitBasisEigenrow unitBasisEigenrow_kron unitBasisEigenrow_of_evaluation
  basisEigenrow subst_hasLeftValue hasLeftValue_of_actsLeft cyclotomic_eigenrow binary_eigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q M N p m s : PTm n} {A B : TraceOrder n}

def PreciseRows (Γ : List (Fm PTm n)) (q M : PTm n) (A : TraceOrder n) : Prop :=
  ∀ k w, (Γ ⊢[PRAAx] primitivePeriod q w M) →
    ∃ L, Γ ⊢[PRAAx] unitBasisEigenrow q k A.E A.a A.dim L

theorem PreciseRows.at_split_prime (r : PreciseRows Γ q M A) (k : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (split : Γ ⊢[PRAAx] dvd M (pred q)) :
    ∃ L, Γ ⊢[PRAAx] unitBasisEigenrow q k A.E A.a A.dim L := by
  have eq := (factor_of_dvd split).eqTrans (mul_comm _ _)
  have h := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) eq (Common.one_le_pred hq.andE₁))
  exact r k _ (primitive_period_stride h (primitive_period_congr eq (primitive_seed_period hq)))

theorem PreciseRows.congr (r : PreciseRows Γ q M A) (eq : Γ ⊢[PRAAx] M ≐ N) :
    PreciseRows Γ q N A :=
  fun k w root => r k w (primitive_period_congr eq.eqSymm root)

theorem PreciseRows.tensor (a : PreciseRows Γ q M A) (b : PreciseRows Γ q N B)
    (hq : Γ ⊢[PRAAx] prime q) (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (valid : Γ ⊢[PRAAx] B.valid) (pos : Γ ⊢[PRAAx] le one (A.dim*B.dim))
    (unit : Γ ⊢[PRAAx] integerRect (A.tensor B).a (A.dim*B.dim) one) :
    PreciseRows Γ q (M*N) (A.tensor B) := by
  intro k w root
  obtain ⟨L,left⟩ := a k _ (primitive_period_stride hn (primitive_period_congr (mul_comm M N) root))
  obtain ⟨R,right⟩ := b k _ (primitive_period_stride hm root)
  have row := unitBasisEigenrow_kron hq valid.andE₂.andE₂.andE₁ left right
  ipra_obtain ⟨_,il,lu,eig⟩ := row
  have unitEq := simple_vector A.a B.a pos
  refine ⟨_,.andI (integral_of_integer hq unit) (.andI il (.andI ?_ eig))⟩
  exact transAt hq (eqAt hq (matMul_congr_right _ one _ one unitEq)) lu

theorem seed_rows (hq : Γ ⊢[PRAAx] prime q) : PreciseRows Γ q one seed := by
  intro k _ _
  refine ⟨evaluationRow one one,unitBasisEigenrow_of_evaluation hq (le_refl one) ?_⟩
  change _ ⊢[PRAAx] basisEigenrow q k (RationalNegacyclic.basis one) one (evaluationRow one one)
  unfold basisEigenrow
  ipra_enter [hi] with [hq] using [subst_prime,subst_hasLeftValue,subst_entry,
    RationalNegacyclic.subst_basis,subst_evaluationRow]
  have i0 := Order.eq_zero_of_lt_one hi
  ipra_rw [RationalNegacyclic.basis_at hi,i0] using [subst_hasLeftValue,RationalNegacyclic.subst_shiftMatrix]
  exact hasLeftValue_of_actsLeft (actsLeft_congr hq
    (matEq_symm (RationalNegacyclic.shift_zero one)) (.eqRefl _) (actsLeft_id _ _ _ _ hq))

theorem cyclotomic_rows_precise (p : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hm : Γ ⊢[PRAAx] le two m) (hs : Γ ⊢[PRAAx] le one s) :
    PreciseRows Γ q (s*succ m) (cyclotomic p m s) :=
  fun k _ root => ⟨_,cyclotomic_eigenrow k hq hs (mul_comm m s) (degree_bound hm hs) root⟩

theorem binary_rows_precise (e : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    PreciseRows Γ q (pw two (succ e)*two) (binary e) := by
  have pos := degree_bound (Γ := Γ) (le_refl two) (pw_one_le Common.one_le_two e)
  have hh := lt_congr (.eqRefl _) ((mul_comm two (pw two e)).eqTrans (pw_succ two e).eqSymm) pos
  exact fun k _ root => ⟨_,binary_eigenrow k hq hh root⟩

#print axioms PreciseRows.at_split_prime
#print axioms PreciseRows.congr
#print axioms PreciseRows.tensor
#print axioms seed_rows
#print axioms cyclotomic_rows_precise
#print axioms binary_rows_precise

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
