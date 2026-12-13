import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitBlock

/-! Supply both integral residue tests in the form consumed by the local charts. Symmetry of the cyclotomic form also identifies the reversed place pairing modulo p². -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open SpreadNeighborOrdinaryBlock (block block_at blockValue subst_blockValue)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_canonical)
open SpreadNeighborCoefficientCount (natural_signed)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open SpreadNeighborIntegralResidue (holds subst_holds read multiply)
open SpreadNeighborKronecker (kron subst_kron outer inner)
open SpreadNeighborCyclotomic (powerBasis form subst_form subst_powerBasis basis_entry exchanged_product)
open CenteredGeometricPrimeModelGuard (totient_positive)
open Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
variable {a b M r s : PTm n}

theorem square_bound (hp : Γ ⊢[PRAAx] Primes.prime p) : Γ ⊢[PRAAx] le one (p*p) :=
  Order.zero_lt_of_eq_succ (square_positive hp)

theorem reads (hM : Γ ⊢[PRAAx] le one M)
    (e : Γ ⊢[PRAAx] x ≐ signed (r+M*a) (M*b)) :
    Γ ⊢[PRAAx] holds x M r := by
  have u := read hM ((recode_congr e).eqTrans (recode_eq _ (signed_canonical _ _)))
  refine .andI u.andE₁ (u.andE₂.eqTrans ?_)
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    (Division.div_mod_add_mul (x := r) (k := a+pred M*b) (Common.pos_of_one_le hM)).andE₂

theorem reads_binary (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p (progression q) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] holds (cell block i j) (p*p) (binary (alpha p q) (beta p q) i j) := by
  have h := roots hp hq ap
  have e := binary_block (square_positive hp) h.andE₁ h.andE₂ hi hj
  have c := (block_at i j hi hj).eqTrans (natural_signed _)
  have u := read (square_bound hp) ((recode_congr c).eqTrans (recode_eq _ (signed_canonical _ _)))
  exact .andI u.andE₁ (u.andE₂.eqTrans ((congrAp2 remF
    ((congrAdd (.eqRefl _) (mul_zero _)).eqTrans (add_zero _)) (.eqRefl _)).eqTrans e.eqSymm))

theorem reads_cyclotomic (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le two q)
    (ap : Γ ⊢[PRAAx] rem p (progression q) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] holds (cell (form (powerBasis q)) i j) (p*p) (pairing p q i j) :=
  reads (square_bound hp) (metric hp (le_trans Common.one_le_two hq) (lower_modulus hq ap) hi hj)

theorem pairing_symmetric (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le two q)
    (ap : Γ ⊢[PRAAx] rem p (progression q) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] rem (pairing p q j i) (p*p) ≐ rem (pairing p q i j) (p*p) := by
  have e := (basis_entry hj hi).eqTrans ((exchanged_product _ _ _).eqTrans (basis_entry hi hj).eqSymm)
  have r := reads_cyclotomic hp hq ap hj hi
  ipra_rw [e] at r using [subst_holds]
  exact r.andE₂.eqSymm.eqTrans (reads_cyclotomic hp hq ap hi hj).andE₂

#print axioms reads_binary
#print axioms pairing_symmetric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
