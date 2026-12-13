import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealCanonical

/-! Read the real integer coefficients of either filling as natural
residues. Negative entries use the same sign convention as the pivot weights. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_agreement {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k a b) : Γ ⊢[PRAAx] agreesAt p k b a :=
  agrees_of_q_embed (q_agree_symm hp (q_agree_embed hp h))

theorem nat_integral (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (natCode a) := by
  refine .impI ?_
  exact .botE _ ((ValuationMul.not_dvd_one hp.andE₁.wk).impE
    (dvd_congr (RationalIntegerNormalization.normalize_unit_denominator _) Prf.hyp0))

def residue (q t : PTm n) := basisWeight q (fstT t)
ipra_subst residue [subst_basisWeight]

theorem filling_residue (p k F r d e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let v := fstT (coefficient F r d e)
    Γ ⊢[PRAAx] agreesAt p k v (natCode (residue (pw p k) v)) := by
  intro v
  have eq : Γ ⊢[PRAAx] v ≐ integerCode (numeratorOf v) :=
    (congrFst (filling_coefficient_code F (succ d) r e)).eqTrans ((fst_pair _ _).eqTrans
      (normalized_integer _))
  exact reverse_agreement hp (agree_congr (.eqRefl _) eq.eqSymm (basis_agreement p k (fstT v) hp))

theorem multiply_natural {p k t y : PTm n} (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k t (natCode y)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply t (natCode a)) (natCode (y*a)) :=
  agree_congr (multiply_commutative _ _) ((multiply_commutative _ _).eqTrans
    (natCode_multiply _ _)) (agree_integral_factor hp (nat_integral p a hp) h)

#print axioms reverse_agreement
#print axioms nat_integral
#print axioms filling_residue
#print axioms multiply_natural

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
