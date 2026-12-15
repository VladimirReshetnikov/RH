import IPRADerivations.Algebra.FiniteSeries.RationalMatrixForm
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral

/-! # Reduce a rectangular rational matrix into a modular coefficient algebra

Use the scalar embedding of the prime-power residue of each entry.
This computation is independent of the truncation degree and of
the parameter used to evaluate the resulting forms. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients subst_coefficients read)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (scalarResidue subst_scalarResidue)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralRows (p A L U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    coefficients (Syn.shift p) (entry (Syn.shift A) (var 0)) (Syn.shift U))
ipra_subst integralRows [Syn.subst_shift,Syn.shift_subst,subst_coefficients,subst_entry]

variable [Coefficients]

def residueCellBody : PTm 2 :=
  let pk := fstT (fstT (var 1))
  let f := sndT (fstT (var 1))
  let rs := fstT (sndT (var 1))
  let A := sndT (sndT (var 1))
  let p := fstT pk
  let k := sndT pk
  coeffScalar (pw p k) f (fstT rs) (sndT rs) (scalarResidue p k (entry A (var 0)))

def residueRow (p k F R S U A : PTm n) :=
  sequence residueCellBody U (pairT (pairT (pairT p k) F) (pairT (pairT R S) A))
omit [Coefficients] in
ipra_subst residueRow [subst_sequence]

theorem residue_row_at (p k F R S U A i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] entry (residueRow p k F R S U A) i ≐
      coeffScalar (pw p k) F R S (scalarResidue p k (entry A i)) := by
  refine (sequence_decode residueCellBody hi).eqTrans ?_
  ipra_eval [residueCellBody,subst_coeffScalar,subst_scalarResidue,subst_entry,pw]

def residueMatrixBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let A := sndT (sndT (var 1))
  residueRow (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (entry A (var 0))

def residueMatrix (p k F R S L U A : PTm n) :=
  sequence residueMatrixBody L (pairT (pairT (pairT p k) (pairT F R)) (pairT (pairT S U) A))
omit [Coefficients] in
ipra_subst residueMatrix [subst_sequence]

theorem residue_matrix_at (p k F R S L U A i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (residueMatrix p k F R S L U A) i ≐ residueRow p k F R S U (entry A i) := by
  refine (sequence_decode residueMatrixBody hi).eqTrans ?_
  ipra_eval [residueMatrixBody,subst_residueRow,subst_entry]

variable [ModularCoefficients]

theorem scaled_entry_scalar (p k F R S X x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X zero x
      (coeffScalar (pw p k) F R S (scalarResidue p k x)) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine scaled_entry_congr (.eqRefl _) (Prf.eqSymm ?_) (scaled_entry_integral p k F R S X zero x hp hx)
  unfold integralRootAt coeffScalar
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  ipra_rw [pw_zero,one_mul,coeff_power_zero] using [subst_coeffScale]

theorem uniform_residue_row (p k F R S X U A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] coefficients p A U) :
    Γ ⊢[PRAAx] uniformPrefix p k F R S X zero U A (residueRow p k F R S U A) := by
  unfold uniformPrefix
  ipra_enter [hi] with [hp,ha] using [subst_prime,subst_coefficients,subst_scaledEntry,subst_entry,subst_residueRow]
  exact scaled_entry_congr (.eqRefl _) (residue_row_at _ _ _ _ _ _ _ _ hi)
    (scaled_entry_scalar _ _ _ _ _ _ _ hp (read _ _ _ _ ha hi))

#print axioms residue_row_at
#print axioms residue_matrix_at
#print axioms scaled_entry_scalar
#print axioms uniform_residue_row

end LeanProofs.IPRA.Algebra.FiniteSeries
