import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTraceSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseConstant

/-! Identify the scalar coefficient buffer of a rational constant
for arbitrary numerators and denominators. This avoids comparing
the underlying rational matrix codes in a local cofactor identity. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianPolynomialMonicCompanion (pad_canonical)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMonicReduction (constant constant_length singleton singleton_length singleton_lookup)
open GaussianRationalPolynomialBuffers (pad_length pad_leading pad_tail padData)
open GaussianRationalSyntheticDivision (canonicalCoefficients qmul_congr qmul_zero_left)
open RationalGaussianEmbedding (embed embed_canonical subst_embed)
open RationalIntegerNormalization (positive_form)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open TerminalInverseConstant (coincides)
open private constructed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseConstant

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem canonical (q m : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (constant (embed q) m) := by
  apply pad_canonical
  unfold canonicalCoefficients
  ipra_enter [hi] using [subst_embed]
  ipra_scope i sh Δ shifting [q]
  ipra_rw [singleton_length (embed q')] at hi
  ipra_rw [le_antisymm (Common.le_of_lt_succ hi) (zero_le i)]
  exact canonical_congr (singleton_lookup _) (embed_canonical _)

private theorem read_at (q m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (scalarRows (TerminalLocalConstant.constant q m) m) i ≐
      entry (constant (embed q) m) i := by
  have hm := positive_form (le_trans (Common.one_le_succ i) hi)
  have bound : Γ ⊢[PRAAx] le i (pred m) := by
    ipra_rw [hm] at hi
    exact Common.le_of_lt_succ hi
  refine (TerminalLocalConstant.read q m i hi).eqTrans ?_
  ipra_cases (lt_or_le i (pred m)) as [before,last] with [hm,bound]
  · have skip : _ ⊢[PRAAx] lt (i+one) m := le_congr
      (congrSucc (succ_eq_add_one i)) hm.eqSymm (Order.succ_le_succ before)
    exact (qmul_congr (delta_unequal _ _ (Common.ne_of_lt skip)) (.eqRefl _)).eqTrans
      ((qmul_zero_left _).eqTrans (pad_leading (singleton (embed q)) _ _ before).eqSymm)
  · have e := le_antisymm bound last
    have hit := (congrAdd e (.eqRefl one)).eqTrans ((succ_eq_add_one _).eqSymm.eqTrans hm.eqSymm)
    have h : le (pred m) i :: Γ ⊢[PRAAx] lt zero (length (singleton (embed q))) :=
      le_congr (.eqRefl one) (singleton_length _).eqSymm (le_refl one)
    have v := (qmul_congr (delta_equal _ _ hit) (.eqRefl (embed q))).eqTrans
      (one_mul_canonical _ (embed_canonical _))
    exact v.eqTrans ((singleton_lookup _).eqSymm.eqTrans
      ((pad_tail (singleton (embed q)) (pred m) zero h).eqSymm.eqTrans
        (entry_congr (.eqRefl _) ((add_zero _).eqTrans e.eqSymm))))

theorem constant_rows (q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] scalarRows (TerminalLocalConstant.constant q m) m ≐ constant (embed q) m := by
  refine constructed _ GaussianRationalPolynomialBuffers.padBody (scalarRows (TerminalLocalConstant.constant q m) m) (constant (embed q) m) m (pred m+length (singleton (embed q))) _
    (padData (singleton (embed q)) (pred m)) (.eqRefl _) (.eqRefl _)
    ((pad_length (singleton (embed q)) (pred m)).eqSymm.eqTrans (constant_length _ m hm)) ?_
  unfold coincides
  ipra_enter [hi] using [TerminalLocalConstant.subst_constant]
  exact read_at _ _ _ hi

#print axioms canonical
#print axioms constant_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
