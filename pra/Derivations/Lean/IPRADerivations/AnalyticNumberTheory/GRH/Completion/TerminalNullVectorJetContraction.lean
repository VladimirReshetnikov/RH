import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetNatural

/-! Compare a rational contraction with a coordinate of a residue sum.
The input vectors may themselves be products in a monic algebra. -/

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

theorem code_at (B : PTm 2) (i x : PTm n) :
    inst2 (natCode B) i x = natCode (inst2 B i x) := by
  simp only [inst2,subst_natCode]

theorem contraction (A W V : PTm 2) (p k N x y l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      agreesAt (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift x))
        (natCode (inst2 W (var 0) (Syn.shift y) *
          entry (inst2 V (var 0) (Syn.shift y)) (Syn.shift l))))) :
    Γ ⊢[PRAAx] agreesAt p k (RationalFiniteSum.sum A N x)
      (natCode (weightedCoordinate W V (pw p k) N y l)) := by
  let C := coordinateBody W V
  refine agree_chain hp ?_ (reverse_agreement hp (agree_remainder p k
    (ap2 (sumF C) N (pairT y l)) hp))
  refine agree_congr (.eqRefl _) (RationalSumConstants.sum_nat_codes C N (pairT y l)) ?_
  refine agree_sum _ _ _ _ _ _ _ hp ?_
  ipra_enter [hi] using [subst_pairT]
  rw [code_at]
  exact agree_congr (.eqRefl _) (natCode_congr (coordinate_body_at _ _ _ _ _).eqSymm)
    (terms.allOpen.wk.impE hi)

theorem vector_contraction (A W V : PTm 2) (p k F N x y l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      agreesAt (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift x))
        (natCode (inst2 W (var 0) (Syn.shift y) *
          entry (inst2 V (var 0) (Syn.shift y)) (Syn.shift l))))) :
    Γ ⊢[PRAAx] agreesAt p k (RationalFiniteSum.sum A N x)
      (natCode (entry (weightedVector W V (pw p k) F N y) l)) :=
  agree_congr (.eqRefl _) (natCode_congr (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm)
    (contraction A W V p k N x y l hp terms)

#print axioms code_at
#print axioms contraction
#print axioms vector_contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
