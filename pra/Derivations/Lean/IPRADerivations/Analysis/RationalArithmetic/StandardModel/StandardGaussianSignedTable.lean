import IPRADerivations.Foundations.FixedSequence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedTable
import IPRADerivations.Analysis.RationalArithmetic.StandardModel.StandardGaussianFiniteFolds
import IPRADerivations.Foundations.NumeralPrimes

/-!
# Encode finite signed integer witness tables

Compile a finite matrix of ordinary signed integers into the length and
reverse-stack format read by the coefficient certificate. The finite
lookup is an object proof at each index and the Gaussian readout is the
corresponding exact integer cast in the standard model.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedTableReading

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed_from_representation embed_congr native)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize normalize_integer normalize_preserves_value)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence vector_table_entry)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open StandardArithmetic (holds_lt)
open StandardGaussian (readGaussian readGaussian_congr readGaussian_represented read_code readInteger readInteger_nat)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq)
open TerminalIntegralCoefficientCertificate (integerScalar integerTable integer_at)

set_option autoImplicit false

variable {k N R : ℕ} {Γ : List (Fm PTm k)}

export LeanProofs.IPRA.Foundations.MasterCertificate
  (vectorCode vector_entry constant_vector_sequence vector_le_constant)

/-- The signed pair of an ordinary integer, in the native certificate format. -/
def signedPair (z : ℤ) : PTm k := pairT (num z.toNat) (num (-z).toNat)

/-- Encode a rectangular integer matrix in the exact order read by the certificate. -/
def signedTable (A : Fin R → Fin N → ℤ) : PTm k :=
  vectorCode fun i => vectorCode fun j => signedPair (A i j)

/-- An exclusive code bound obtained by replacing both parts of every signed cell by the cap. -/
def signedTableSearchBound (rows cols cap : PTm k) : PTm k :=
  succ (sequence (var 1) rows (sequence (var 1) cols (pairT cap cap)))

ipra_subst signedTableSearchBound [subst_sequence,subst_pairT,ConciseIPRA.PTm.subst_succ]

/-- A bounded integer matrix has a code below this literal primitive-recursive bound. -/
theorem signed_table_lt_search_bound (A : Fin R → Fin N → ℤ) (M : ℕ)
    (h : ∀ i j, |A i j| ≤ (M : ℤ)) :
    Γ ⊢[PRAAx] lt (signedTable A) (signedTableSearchBound (num R) (num N) (num M)) := by
  apply Order.lt_succ_of_le
  refine vector_le_constant _ _ (fun i => vector_le_constant _ _ fun j => ?_)
  obtain ⟨lo, hi⟩ := abs_le.mp (h i j)
  have pos : (A i j).toNat ≤ M := by omega
  have neg : (-A i j).toNat ≤ M := by omega
  exact pairT_mono (num_le pos) (num_le neg)

/-- Lookup of a signed witness cell returns its literal positive and negative parts. -/
theorem signed_table_cell (A : Fin R → Fin N → ℤ) (i : Fin R) (j : Fin N) :
    Γ ⊢[PRAAx] cell (signedTable A) (num i.val) (num j.val) ≐ signedPair (A i j) :=
  vector_table_entry (fun a b => signedPair (A a b)) i j

/-- The real-axis embedding of a signed witness cell reads as its signed difference. -/
theorem read_integer_scalar (q : PTm k) (e : Fin k → ℕ) :
    readGaussian (integerScalar q) e = ⟨readInteger ⟨fstT q, sndT q⟩ e, 0⟩ := by
  let a : ZT k := ⟨fstT q, sndT q⟩
  have eq := normalize_integer (Γ := []) a a one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))
  have rep := embed_from_representation (Γ := []) (normalize a one) a one
    (normalize_preserves_value a one (le_refl one))
  have oneE : termValue (one : PTm k) e = 1 := eval_numeral 1 e
  have h := readGaussian_represented _ _ _ e rep (by rw [oneE]; exact Nat.zero_lt_one)
  rw [native,(read_code a (ZT.ofNat zero) e).1,(read_code a (ZT.ofNat zero) e).2,readInteger_nat] at h
  exact (readGaussian_congr e (embed_congr eq.eqSymm)).trans (by
    simpa only [a,oneE,StandardArithmetic.eval_zero,Nat.cast_one,Nat.cast_zero,_root_.div_one] using h)

/-- An ordinary signed integer survives the finite certificate's scalar codec exactly. -/
theorem read_signed_scalar (z : ℤ) (e : Fin k → ℕ) :
    readGaussian (integerScalar (signedPair z)) e = (z : ℂ) := by
  rw [read_integer_scalar]
  apply Complex.ext
  · change readInteger ⟨fstT (signedPair z), sndT (signedPair z)⟩ e = (z : ℝ)
    simp only [readInteger,signedPair,StandardArithmetic.eval_eq e (fst_pair _ _),
      StandardArithmetic.eval_eq e (snd_pair _ _),eval_numeral]
    have h : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
    exact_mod_cast h
  · simp

/-- The actual integer witness matrix is read back at the evaluated dimensions. -/
theorem read_signed_table (r c : PTm k) (e : Fin k → ℕ)
    (A : Fin (termValue r e) → Fin (termValue c e) → ℤ)
    (i : Fin (termValue r e)) (j : Fin (termValue c e)) :
    readGaussian (cell (integerTable (signedTable A) r c) (num i.val) (num j.val)) e = (A i j : ℂ) := by
  have h : ([] : List (Fm PTm k)) ⊢[PRAAx]
      lt (num i.val) r ⟶ lt (num j.val) c ⟶
      cell (integerTable (signedTable A) r c) (num i.val) (num j.val) ≐
        integerScalar (cell (signedTable A) (num i.val) (num j.val)) :=
    .impI (.impI (integer_at _ _ _ _ _ Prf.hyp1 Prf.hyp0))
  have val := naturalTerms_sound h e (by simp)
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt))
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using j.isLt))
  have scalarEq : ([] : List (Fm PTm k)) ⊢[PRAAx]
      integerScalar (cell (signedTable A) (num i.val) (num j.val)) ≐ integerScalar (signedPair (A i j)) := by
    ipra_congr (integerScalar (var 0) : PTm 1) with [signed_table_cell A i j]
  exact (read_eq_of_value_eq e val).trans ((readGaussian_congr e scalarEq).trans (read_signed_scalar _ e))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedTableReading
