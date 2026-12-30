import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianBalancedRadiusSyntax
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedPoint
import IPRADerivations.Foundations.BoundedSyntaxBackwardInduction
import IPRADerivations.Core.PredecessorBounds
import IPRADerivations.Core.EvalTactics

/-! # Horner polynomials from two lists of signed coefficients

Each signed list consists of positive and negative parts in increasing
power order. Reversing both lists into Horner buffers and forming their
linear combination preserves the slots even if leading terms vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedQuadraticPolynomial

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntaxBackwardInduction (reverse_le reverse_complement)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalCoefficientScaling (scaled scaled_lookup scaled_length evaluation_linearity subst_scaled)
open GaussianRationalPolynomialBuffers (added added_lookup added_length added_evaluation subst_added)
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianSignedPoint (signedPoint subst_signedPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 :=
  let k := monus (fstT (var 1)) (var 0)
  let t := sndT (var 1)
  signedPoint (entry (fstT t) k) (entry (sndT t) k)

def buffer (m A B : PTm n) :=
  sequence body m (pairT (pred m) (pairT A B))

def polynomial (W m A B C D : PTm n) :=
  added (buffer m A B) (scaled (buffer m C D) W) m

ipra_subst buffer [PTm.subst_pred]
ipra_subst polynomial [subst_added,subst_scaled,subst_buffer]

theorem buffer_length (m A B : PTm n) :
    Γ ⊢[PRAAx] length (buffer m A B) ≐ m := sequence_length _ _ _

theorem polynomial_length (W m A B C D : PTm n) :
    Γ ⊢[PRAAx] length (polynomial W m A B C D) ≐ m := added_length _ _ _

private theorem body_at (N A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (pairT N (pairT A B)) ≐
      signedPoint (entry A (monus N i)) (entry B (monus N i)) := by
  ipra_eval [body,subst_signedPoint,subst_entry]

private theorem address (m k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] lt (monus (pred m) k) m :=
  lt_of_le_of_lt (reverse_le _ _ (Common.le_pred_of_lt hk))
    (Common.pred_lt (Common.pos_of_one_le (le_trans (Common.one_le_succ k) hk)))

theorem buffer_coefficient (m A B k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] coefficient (buffer m A B) (pred m) k ≐ signedPoint (entry A k) (entry B k) := by
  refine (sequence_decode body (x := pairT (pred m) (pairT A B)) (address m k hk)).eqTrans
    ((body_at (pred m) A B _).eqTrans ?_)
  ipra_rw [reverse_complement (pred m) k (Common.le_pred_of_lt hk)] using [subst_signedPoint,subst_entry]

theorem coefficient_at (W m A B C D k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] coefficient (polynomial W m A B C D) (pred m) k ≐
      qadd (signedPoint (entry A k) (entry B k)) (qmul W (signedPoint (entry C k) (entry D k))) := by
  have hi := address m k hk
  have hs := lt_congr (.eqRefl _) (buffer_length m C D).eqSymm hi
  exact (added_lookup (buffer m A B) (scaled (buffer m C D) W) m _ hi).eqTrans
    (qadd_congr (buffer_coefficient m A B k hk) ((scaled_lookup _ W _ hs).eqTrans
      (qmul_congr (.eqRefl _) (buffer_coefficient m C D k hk))))

theorem evaluation (W m A B C D z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial W m A B C D) z ≐
      qadd (evaluate (buffer m A B) z) (qmul W (evaluate (buffer m C D) z)) :=
  (added_evaluation (buffer m A B) (scaled (buffer m C D) W) m z (buffer_length m A B)
    ((scaled_length _ _).eqTrans (buffer_length m C D))).eqTrans
    (qadd_congr (.eqRefl _) (evaluation_linearity _ _ _))

#print axioms buffer_length
#print axioms polynomial_length
#print axioms buffer_coefficient
#print axioms coefficient_at
#print axioms evaluation

end LeanProofs.IPRA.Analysis.GaussianSignedQuadraticPolynomial
