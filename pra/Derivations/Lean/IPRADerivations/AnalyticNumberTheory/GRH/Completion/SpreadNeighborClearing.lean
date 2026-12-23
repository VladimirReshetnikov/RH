import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegral
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScalarResidue
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner

/-! Read the signed parts of a rational coordinate by clearing its
prescribed denominator. The resulting residue can be tested against
the trace row using one natural congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborClearing

open_ipra
open LeanProofs.IPRA.Analysis
open RationalIntegerNormalization (normalize normalize_integer normalize_preserves_value)
open RationalGaussianEmbedding (embed native embed_congr embed_canonical embed_from_representation)
open GaussianTranslatedNonconstant (recode recode_canonical recode_eq)
open GaussianRationalHorner (qmul subst_qmul qmul_canonical qmul_represents represents_congr canonical_unique)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRootAlgebra (equal_of_values re_mul im_mul)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_one)
open SpreadNeighborIntegral (integer subst_integer)
open SpreadNeighborScalar (plus minus residue subst_residue)
open SpreadNeighborNumerator (reads)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clear (q D : PTm n) := qmul q (signed D zero)
def reciprocal (D : PTm n) := embed (normalize (ZT.ofNat one) D)
def check (q D r : PTm n) :=
  integer (clear q D) ⋏ (rem (residue (clear q D) D) D ≐ rem r D)

ipra_subst clear [subst_qmul,subst_signed]
ipra_subst check [subst_clear,subst_integer,subst_residue]

variable {q D r : PTm n}

theorem divide (a b : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (signed a b) (reciprocal D) ≐ embed (normalize (⟨a,b⟩ : ZT n) D) := by
  let z : ZT n := ⟨a,b⟩
  have e := normalize_integer (Γ := Γ) z z one (le_refl _)
    (ZT.derive (by simp [ZT.toZ_mul, ZT.toZ_ofNat]))
  refine canonical_unique _ _ (native z) D (qmul_canonical _ _) (embed_canonical _) hD ?_
    (embed_from_representation _ _ _ (normalize_preserves_value _ _ hD))
  refine represents_congr (qmul_congr (embed_congr e) (.eqRefl _)) ?_ (one_mul _)
    (qmul_represents _ _ _ _ _ _ (le_refl one) hD
      (embed_from_representation _ _ _ (normalize_preserves_value z _ (le_refl _)))
      (embed_from_representation _ _ _ (normalize_preserves_value (ZT.ofNat one) _ hD)))
  apply equal_of_values <;> simp [native,re_mul,im_mul,eval_re_code,eval_im_code]

theorem recover (hD : Γ ⊢[PRAAx] le one D) (q : PTm n) :
    Γ ⊢[PRAAx] qmul (clear q D) (reciprocal D) ≐ recode q := by
  have inv : Γ ⊢[PRAAx] qmul (signed D zero) (reciprocal D) ≐ qone :=
    (divide _ _ hD).eqTrans ((embed_congr (normalize_integer _ (ZT.ofNat one) D hD
      (ZT.derive (by rw [ZT.toZ_mul]; simp [ZT.toZ,ZT.ofNat])))).eqTrans signed_one)
  exact (qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) inv).eqTrans
    ((qmul_recode_left _ _).eqSymm.eqTrans (qmul_one_right _ (recode_canonical _))))

theorem read (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] check q D r) :
    Γ ⊢[PRAAx] reads q D (plus (clear q D)) (minus (clear q D)) r := by
  have e := (recode_eq _ (qmul_canonical _ _)).eqSymm.eqTrans h.andE₁
  refine .andI ((recover hD q).eqSymm.eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (divide _ _ hD))) ?_
  have pos := Common.pos_of_one_le hD
  refine (rem_add_mul' (q := minus (clear q D)) pos).eqSymm.eqTrans
    ((congrAp2 remF ?_ (.eqRefl _)).eqTrans (rem_add_congr pos (.eqRefl _) h.andE₂))
  unfold residue
  ipra_rw [pos,pred_succ]
  ipra_ring

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborClearing
