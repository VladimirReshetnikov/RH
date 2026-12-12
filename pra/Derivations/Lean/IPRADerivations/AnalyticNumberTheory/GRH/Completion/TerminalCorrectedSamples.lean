import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossInverse

/-! Test the corrected norm on finite root samples. Either inspect the
single reduced element or inspect its three factors independently.
In the second test, the only cross multiplication is at the level of a
single embedding, before raising to the common degree. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram.Data

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicRootSlackProduct (productSlack)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianExactMonicSampleSeparation (bezoutIdentity)
open GaussianPolynomialMonicCompanion (monic_length monic_head values_length rowShape)
open GaussianRationalEulerDerivative (eulerCoefficients)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialBuffers (appendZero)
open GaussianRationalReciprocal (bounded_product bounded_power bound_congr)
open GaussianRationalSlackRemoval (precision slack_removal_at)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicExactEmbeddingCap (polynomial stageValueCaps norm_slack_at_exact_samples)
open RationalMonicScalarNorm (norm)
open RationalMonicVandermondeResidual (coefficientRows)
open TerminalCrossInverse (inverse cofactor)
open TerminalCrossRemainder (coefficients)
open TerminalCrossScalar (rows shaped ready)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def vector (W : PTm n) := coefficients (rows W a.degree) a.degree

def separable (W : PTm n) :=
  let C := polynomial a.F a.degree
  inverse C a.degree (a.vector W) (pred a.degree) (eulerCoefficients C a.degree) a.degree

def companion (W : PTm n) :=
  let C := polynomial a.F a.degree
  cofactor C a.degree (a.vector W) (pred a.degree) (eulerCoefficients C a.degree) a.degree

theorem bezout (W : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (h : Γ ⊢[PRAAx] a.separable W) :
    Γ ⊢[PRAAx] bezoutIdentity (polynomial a.F a.degree) (a.companion W) (appendZero (a.vector W)) := by
  let m := a.degree
  have split : Γ ⊢[PRAAx] m ≐ succ (monus m one) := (eq_add_of_le hm).eqTrans (by ipra_ring)
  have back := (congrSucc ((congrPred split).eqTrans (pred_succ _))).eqTrans split.eqSymm
  exact TerminalCrossInverse.separable _ m (a.vector W) (pred m) hm
    (monic_length (coefficientRows a.F m) m (embed scalarZero))
    (monic_head (coefficientRows a.F m) m (embed scalarZero))
    ((values_length _ m _).eqTrans back.eqSymm) h

def clock (X U V K : PTm n) :=
  precision (embed (norm a.F X a.degree)) (pw U a.degree) (pw V a.degree)
    (one+productSlack U V K a.degree)

def samples (X W U V K : PTm n) :=
  stageValueCaps a.F X (a.companion W) (appendZero (a.vector W)) a.degree U V K (a.clock X U V K)

theorem estimated (X W U V K : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hX : Γ ⊢[PRAAx] rowShape X a.degree zero)
    (hv : Γ ⊢[PRAAx] le one V) (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.samples X W U V K) :
    Γ ⊢[PRAAx] bounded (embed (norm a.F X a.degree)) (pw U a.degree) (pw V a.degree) :=
  slack_removal_at _ _ _ (one+productSlack U V K a.degree) (pw_one_le hv a.degree)
    (norm_slack_at_exact_samples a.F X _ _ a.degree U V K (a.clock X U V K)
      (.andI hm (.andI (shaped _ _) hX)) hv (a.bezout W hm sep) h)

theorem direct (r W U V K : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hv : Γ ⊢[PRAAx] le one V) (sep : Γ ⊢[PRAAx] a.separable W)
    (h : Γ ⊢[PRAAx] a.samples (a.H r) W U V K) :
    Γ ⊢[PRAAx] bounded (embed (a.q r)) (pw U a.degree) (pw V a.degree) :=
  a.estimated _ _ _ _ _ hm (a.input_at r hm).andE₂.andE₂ hv sep h

private theorem distribute (D G Z u m : PTm n) :
    Γ ⊢[PRAAx] pw (D*pw G u*Z) m ≐ pw D m*pw (pw G m) u*pw Z m := by
  have comm : Γ ⊢[PRAAx] pw (pw G u) m ≐ pw (pw G m) u :=
    (pw_pow G u m).eqTrans ((congrAp2 powF (mul_comm u m) (.eqRefl G)).eqTrans (pw_pow G m u).eqSymm)
  exact (pw_mul_bases _ _ _).eqTrans
    (congrMul ((pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) comm)) (.eqRefl _))

theorem separate (r U V A B C E L M : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hv : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one B)
    (he : Γ ⊢[PRAAx] le one E) (hp : Γ ⊢[PRAAx] le one M)
    (hd : Γ ⊢[PRAAx] bounded (embed (norm a.F a.D a.degree)) (pw A a.degree) (pw B a.degree))
    (hg : Γ ⊢[PRAAx] bounded (embed (norm a.F a.G a.degree)) (pw C a.degree) (pw E a.degree))
    (hz : Γ ⊢[PRAAx] bounded (embed (norm a.F a.Z a.degree)) (pw L a.degree) (pw M a.degree))
    (h : Γ ⊢[PRAAx] le (A*pw C (a.auxiliary r)*L*V) (U*(B*pw E (a.auxiliary r)*M))) :
    Γ ⊢[PRAAx] bounded (embed (a.q r)) (pw U a.degree) (pw V a.degree) := by
  let m := a.degree
  let u := a.auxiliary r
  have mid := bounded_power _ _ _ u (pw_one_le he m) hg
  have first := bounded_product _ _ _ _ _ _ (pw_one_le hb m) (pw_one_le (pw_one_le he m) u) hd mid
  have last := bounded_product _ _ _ _ _ _ (positive_product _ _ (pw_one_le hb m)
    (pw_one_le (pw_one_le he m) u)) (pw_one_le hp m) first hz
  have eq := bound_congr (a.factors r hm).eqSymm (distribute A C L u m).eqSymm
    (distribute B E M u m).eqSymm last
  exact bounded_radius_mono _ _ _ _ _
    (pw_one_le (positive_product _ _ (positive_product _ _ hb (pw_one_le he u)) hp) m)
    (pw_one_le hv m) (le_congr (pw_mul_bases _ _ _) (pw_mul_bases _ _ _) (pw_le_pw m h)) eq

#print axioms direct
#print axioms separate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGram.Data
