import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitAction

/-! Only first-column replacements by each reduced cofactor need
testing on a common cyclic lattice. Keep the scalar power and the
polynomial quotient in the original cofactor identity. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder_shape width)
open RationalPrimeValuation (nonzero ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalCrossScalar (rows shaped)
open TerminalIndexSplit (raw)
open TerminalIndexStack (equation residue stable)
open TerminalIndexedAction (action)
open TerminalLocalCoefficient (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_shape (F m X d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rowShape (residue F m X d) m zero := by
  have t : Γ ⊢[PRAAx] GaussianPolynomialMonicHornerReduction.input (rows F m) (rows X (succ d)) m zero zero d :=
    .andI hm (.andI (sequence_length _ _ _) (.andI (shaped F m) (.andI (sequence_length _ _ _) (shaped _ _))))
  have h := remainder_shape _ _ _ _ _ _ t
  have e : Γ ⊢[PRAAx] width zero zero (succ d) ≐ zero := by unfold width; ipra_ring
  unfold rowShape residue
  ipra_enter [hi] with [e] using [width]
  have row := h.allOpen.wk.impE hi
  simp only [Syn.shift,width,RationalPolynomialMonicHornerReductionGaussianEmbedding.subst_remainder,TerminalCrossScalar.subst_rows,PTm.subst_zero,PTm.subst_succ,PTm.subst_add,PTm.subst_mul] at row
  exact row.eqTrans (congrSucc e)

def cofactorImage (F m B C e : PTm n) := image (rows F m) (residue F m C e) B m

def cofactor (p F m A k d C e W w j c B : PTm n) :=
  le j c ⋏ length W ≐ succ w ⋏
  equation (polynomial (rows F m) m) (raw A k d)
    (RationalPolynomialGaussianEmbedding.coefficients C (succ e)) W (ratio p j zero) ⋏
  minors p B (cofactorImage F m B C e) m

theorem stable_of_cofactor (p F m A k d C e W w j c B K H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hc : Γ ⊢[PRAAx] coefficients p H m)
    (h : Γ ⊢[PRAAx] shifts (action (rows F m) K m) H B m)
    (t : Γ ⊢[PRAAx] cofactor p F m A k d C e W w j c B) :
    Γ ⊢[PRAAx] stable p F m A k d C e W w j c B (coordinatesAt H B (cofactorImage F m B C e) m) := by
  unfold cofactor at t
  ipra_rcases t as ⟨bound,len,eq,tests⟩
  have q := ordinary p (rows F m) K (residue F m C e) H B m hp hm (shaped F m)
    (residue_shape F m C e hm) hn hc h tests
  exact .andI bound (.andI len (.andI eq q))

#print axioms residue_shape
#print axioms stable_of_cofactor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
