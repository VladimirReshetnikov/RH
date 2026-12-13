import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstCollect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridRepresentatives

/-! The coefficient vector matrix and the corresponding slot monomial table. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def expanded (p F S H M d U N i : PTm n) :=
  expansion p F S H M d U (degreeCounts (succ d) i N) N
ipra_subst expanded [subst_expansion,subst_degreeCounts]

def matrix (p F S H M d U N : PTm 1) : PTm 3 :=
  let x := var 2
  coeff (pw (inst1 p x) (succ (inst1 H x))) (inst1 F x)
    (expanded (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 M x)
      (inst1 d x) (inst1 U x) (inst1 N x) (var 0)) (var 1)

def images (p F S H X b N : PTm 1) : PTm 2 :=
  let x := var 1
  monomial (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 X x)
    (degreeCounts (inst1 b x) (var 0) (inst1 N x)) (inst1 N x)

theorem matrix_at (p F S H M d U N : PTm 1) (i j x : PTm n) :
    inst3 (matrix p F S H M d U N) i j x =
      coeff (pw (inst1 p x) (succ (inst1 H x))) (inst1 F x)
        (expanded (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 M x)
          (inst1 d x) (inst1 U x) (inst1 N x) i) j := by
  simp only [matrix,inst3,subst_coeff,pw,subst_ap2,PTm.subst_succ,subst_expanded,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem images_at (p F S H X b N : PTm 1) (i x : PTm n) :
    inst2 (images p F S H X b N) i x =
      monomial (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 X x)
        (degreeCounts (inst1 b x) i (inst1 N x)) (inst1 N x) := by
  simp only [images,inst2,subst_monomial,subst_degreeCounts,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

#print axioms matrix_at
#print axioms images_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
