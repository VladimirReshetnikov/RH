import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitMetric

/-! The two tensor embeddings at a place are paired in opposite orders. Their cyclotomic factors have equal residues after reversal, so the resulting sum computes the Kronecker reference form modulo p². -/

set_option autoImplicit false
set_option maxHeartbeats 260000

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

def width (q : PTm n) := phi q * two

def coefficient (p q i j : PTm n) :=
  pw (alpha p q) (quo i (phi q)) * pw (beta p q) (quo j (phi q))

def mixed (p q i j : PTm n) :=
  coefficient p q i j * pairing p q (rem i (phi q)) (rem j (phi q))

def total (p q i j : PTm n) := mixed p q i j + mixed p q j i

def reference (q : PTm n) := kron block (form (powerBasis q)) two (phi q) two (phi q)

ipra_subst width [phi]
ipra_subst coefficient [subst_alpha,subst_beta,phi]
ipra_subst mixed [subst_coefficient,subst_pairing,phi]
ipra_subst total [subst_mixed]
ipra_subst reference [subst_kron,SpreadNeighborOrdinaryBlock.subst_block,subst_form,subst_powerBasis,phi]

theorem total_congr (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le two q)
    (ap : Γ ⊢[PRAAx] rem p (progression q) ≐ one) (i j : PTm n) :
    let f := phi q
    Γ ⊢[PRAAx] rem (total p q i j) (p*p) ≐
      rem (binary (alpha p q) (beta p q) (quo i f) (quo j f) *
        pairing p q (rem i f) (rem j f)) (p*p) := by
  have v := totient_positive q (le_trans Common.one_le_two hq)
  have s := pairing_symmetric hp hq ap (inner i v) (inner j v)
  have h := rem_mul_congr2 (square_positive hp) (.eqRefl (rem (coefficient p q j i) (p*p))) s
  refine (rem_add_congr (square_positive hp) (.eqRefl _) h).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  unfold mixed coefficient binary
  ipra_ring

theorem tensor_metric (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le two q)
    (ap : Γ ⊢[PRAAx] rem p (progression q) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (width q)) (hj : Γ ⊢[PRAAx] lt j (width q)) :
    Γ ⊢[PRAAx] holds (cell (reference q) i j) (p*p) (total p q i j) := by
  have h := le_trans Common.one_le_two hq
  have v := totient_positive q h
  have b := reads_binary hp h ap (outer v hi) (outer v hj)
  have c := reads_cyclotomic hp hq ap (inner i v) (inner j v)
  have s := multiply (square_bound hp) b c
  unfold reference
  ipra_rw [SpreadNeighborKronecker.read _ _ hi hj] using [subst_holds]
  exact .andI s.andE₁ (s.andE₂.eqTrans (total_congr hp hq ap i j).eqSymm)

#print axioms tensor_metric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
