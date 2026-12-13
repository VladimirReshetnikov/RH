import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralWeight

/-! The rational transpose pairing, with all but the degree-d words masked out. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open MinorSubst (degreeWord subst_degreeWord)
open VectorJet (fixedColumn fixed_column_at common subst_common common_clears cleared_agreement
  factors_at nat_integral multiply_natural vector_contraction)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr subst_natCode)
open Products (fact)
open ReplayLinear (mask code dualWeight dual_weight_at dualColumn commonOrder)
open RationalDeterminantPrimeIntegral (integral subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projected (d U j z : PTm n) := eqb (code d U j) (pairT j d) * z
ipra_subst projected [ReplayLinear.subst_code,subst_eqb]

def pairingBody (d U i : PTm 1) (G : PTm 2) (B : PTm 3) : PTm 2 :=
  let x := fstT (var 1)
  let l := sndT (var 1)
  let z := entry (inst3 B (var 0) (inst1 i x) x) l
  multiply (inst2 G (var 0) x)
    (natCode (projected (inst1 d x) (inst1 U x) (var 0) z))

def pairing (d U i : PTm 1) (G : PTm 2) (B : PTm 3) (J x l : PTm n) :=
  RationalFiniteSum.sum (pairingBody d U i G B) J (pairT x l)
ipra_subst pairing [RationalFiniteSum.subst_sum]

theorem pairing_body_at (d U i : PTm 1) (G : PTm 2) (B : PTm 3) (j x l : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairingBody d U i G B) j (pairT x l) ≐
      multiply (inst2 G j x) (natCode (projected (inst1 d x) (inst1 U x) j
        (entry (inst3 B j (inst1 i x) x) l))) := by
  ipra_eval [pairingBody,subst_inst1,subst_inst2,subst_inst3,subst_entry,subst_projected,subst_natCode,
    subst_multiply]
  have ex := fst_pair (Γ := Γ) x l
  refine multiply_congr (congrInst2 G (.eqRefl _) ex) (natCode_congr ?_)
  refine congrMul (.eqRefl _) (entry_congr ?_ (.eqRefl _))
  refine congrInst3 B (.eqRefl j) ?_ ex
  ipra_congr (inst1 i (var 0) : PTm 1) with [ex] using [subst_inst1]

theorem projected_word (d U j z : PTm n) (h : Γ ⊢[PRAAx] degreeWord d U j d) :
    Γ ⊢[PRAAx] projected d U j z ≐ z :=
  (congrMul (eqb_of_eq (congrPairT h.andE₁ h.andE₂)) (.eqRefl _)).eqTrans (one_mul _)

theorem projected_other (d U j z : PTm n) (h : Γ ⊢[PRAAx] neg (degreeWord d U j d)) :
    Γ ⊢[PRAAx] projected d U j z ≐ zero := by
  refine mul_eq_zero_of_left (eqb_of_ne (.impI (h.wk.impE (.andI ?_ ?_))))
  · exact ((fst_pair _ _).eqSymm.eqTrans (congrFst Prf.hyp0)).eqTrans (fst_pair _ _)
  · exact ((snd_pair _ _).eqSymm.eqTrans (congrSnd Prf.hyp0)).eqTrans (snd_pair _ _)

#print axioms pairing_body_at
#print axioms projected_word
#print axioms projected_other

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
