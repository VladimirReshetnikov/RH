import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport

/-! # Squared norms of real parts

Split every Gaussian square into two squares on the real axis,
then discard the nonnegative imaginary contribution in a sum. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.GaussianRealEnergy

open_ipra
open GaussianPositiveRealArithmetic (positive positive_add positive_congr positive_embed
  positive_sum positiveTerms subst_positive)
open GaussianRationalConjugation (point subst_point point_congr point_embed)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul subst_qmul positive_product)
open GaussianRationalL1 (raw_den_positive raw_represents nonnegative_of_representation)
open GaussianRationalMetric (qnormSq_represents qsub subst_qsub)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalGaussianEmbedding (embed embed_add embed_multiply subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N x b : PTm n}

theorem norm_positive (q : PTm n) :
    Γ ⊢[PRAAx] positive (qmul (point q) q) := by
  have hd := raw_den_positive (Γ := Γ) q
  have hp := positive_embed _ (nonnegative_of_representation _ _ _ (positive_product _ _ hd hd)
    (qnormSq_represents q _ _ hd (raw_represents q)))
  exact positive_congr ((actual_squared_norm q).eqSymm.eqTrans (qmul_commutative _ _)) hp

theorem split (q : PTm n) :
    let a := embed (fstT q)
    let b := embed (sndT q)
    Γ ⊢[PRAAx] qmul (point q) q ≐ qadd (qmul (point a) a) (qmul (point b) b) := by
  intro a b
  refine (qmul_commutative _ _).eqTrans ((actual_squared_norm _).eqTrans ?_)
  refine (embed_add _ _).eqTrans (qadd_congr ?_ ?_)
  · exact (embed_multiply _ _).eqTrans (qmul_congr (point_embed _).eqSymm (.eqRefl _))
  · exact (embed_multiply _ _).eqTrans (qmul_congr (point_embed _).eqSymm (.eqRefl _))

private theorem drop (a b c : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub b (qadd a c)) c ≐ qsub b a := by ipra_gauss_eq

def squared (Y : PTm 2) : PTm 2 := qmul (point Y) Y

theorem squared_at (Y : PTm 2) (i x : PTm n) :
    inst2 (squared Y) i x = qmul (point (inst2 Y i x)) (inst2 Y i x) := by
  simp only [squared,inst2,subst_qmul,subst_point]

theorem real_bound (Y : PTm 2)
    (h : Γ ⊢[PRAAx] positive (qsub b (sum (squared Y) N x))) :
    Γ ⊢[PRAAx] positive (qsub b (sum (squared (embed (fstT Y))) N x)) := by
  let A := squared (embed (fstT Y))
  let B := squared (embed (sndT Y))
  have e : Γ ⊢[PRAAx] sum (squared Y) N x ≐ qadd (sum A N x) (sum B N x) := by
    refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_add A B N x)
    ipra_qsum_congr [_hi]
    simp only [A,B,squared_at]
    simp only [inst2,subst_embed,subst_fstT,subst_sndT]
    exact split _
  have pos : Γ ⊢[PRAAx] positive (sum B N x) := by
    apply positive_sum
    unfold positiveTerms
    ipra_enter [_hi] using [subst_positive,subst_inst2]
    rw [show B = squared (embed (sndT Y)) from rfl,squared_at]
    exact norm_positive _
  ipra_rw [e] at h using [subst_qsub,subst_positive]
  exact positive_congr (drop _ _ _) (positive_add _ _ h pos)

#print axioms norm_positive
#print axioms split
#print axioms real_bound

end LeanProofs.IPRA.Analysis.GaussianRealEnergy
