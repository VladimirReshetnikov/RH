import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceSelector

/-! Evaluate a finite source polynomial in the lifted algebra. Each label carries its natural multiplicity and the full-degree test. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open LiftDual (projected subst_projected)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  coordinateBody coordinate_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readWeight (d U : PTm 1) (R : PTm 3) : PTm 2 :=
  let x := fstT (fstT (var 1))
  let t := sndT (fstT (var 1))
  projected (inst1 d x) (inst1 U x) (var 0) (inst3 R (var 0) t x)

def readImage (p F S H d U : PTm 1) : PTm 2 :=
  let x := fstT (fstT (var 1))
  let X := sndT (var 1)
  monomial (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) X
    (degreeCounts (succ (inst1 d x)) (var 0) (inst1 U x)) (inst1 U x)

def readSource (p F S H d U : PTm 1) (R : PTm 3) (J x t X : PTm n) :=
  weightedVector (readWeight d U R) (readImage p F S H d U)
    (pw (inst1 p x) (succ (inst1 H x))) (inst1 F x) J (pairT (pairT x t) X)
ipra_subst readSource [subst_weightedVector,subst_inst1]

theorem read_weight_at (d U : PTm 1) (R : PTm 3) (j x t X : PTm n) :
    Γ ⊢[PRAAx] inst2 (readWeight d U R) j (pairT (pairT x t) X) ≐
      projected (inst1 d x) (inst1 U x) j (inst3 R j t x) := by
  ipra_eval [readWeight,subst_projected,subst_inst1,subst_inst3]
  have e := fst_pair (Γ := Γ) (pairT x t) X
  exact congrMul (.eqRefl _) (congrInst3 R (.eqRefl j) ((congrSnd e).eqTrans (snd_pair _ _))
    ((congrFst e).eqTrans (fst_pair _ _)))

theorem read_image_at (p F S H d U : PTm 1) (j x t X : PTm n) :
    Γ ⊢[PRAAx] inst2 (readImage p F S H d U) j (pairT (pairT x t) X) ≐
      monomial (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) X
        (degreeCounts (succ (inst1 d x)) j (inst1 U x)) (inst1 U x) := by
  ipra_eval [readImage,subst_monomial,subst_degreeCounts,subst_inst1]

#print axioms read_weight_at
#print axioms read_image_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
