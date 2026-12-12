import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramCompletion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossEmbeddings

/-! Transfer the aggregate bounds on the paired completion tables
to bounds on nearby scalar observations with their explicit error. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianPositiveRealArithmetic (sign subst_sign)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialBuffers (appendZero)
open GaussianScalarListedDiagonal (listBody)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalMonicScalarNorm (norm)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open TerminalCrossEmbeddings (observations)
open TerminalGramCompletion (side paired)
open TerminalSourceShortNorm (stackedRows)

namespace TerminalGramObservations

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pair (T h b N k r L M i : PTm n) :=
  let z := entry T i
  let B := stackedRows (fstT z) (fstT (sndT z)) h b N k
  let C := stackedRows (fstT z) (sndT (sndT z)) h b N k
  side (one : PTm 2) B (b*h) k r zero L M ⋏ side (one : PTm 2) C (b*h) k r zero L M

def tests (T h b N k m r L M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ pair (Syn.shift T) (Syn.shift h) (Syn.shift b) (Syn.shift N) (Syn.shift k)
    (Syn.shift r) (Syn.shift L) (Syn.shift M) (var 0))

def price (k r L M U V : PTm n) :=
  rationalLE (multiply L (power M (monus k r))) (normalize (ZT.ofNat U) V)

ipra_subst price

private theorem estimate (x y U V K D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded x y K D)
    (cap : Γ ⊢[PRAAx] bounded y U V) :
    Γ ⊢[PRAAx] bounded x (U*D+K*V) (V*D) := by
  ipra_metric_chain [near,cap]

theorem factors (T h b N k m r L M U V Y t K : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r k) (hs : Γ ⊢[PRAAx] sign M)
    (hv : Γ ⊢[PRAAx] le one V) (pay : Γ ⊢[PRAAx] price k r L M U V)
    (rows : Γ ⊢[PRAAx] tests T h b N k m r L M)
    (near : Γ ⊢[PRAAx] observations T h b N k m Y t K) :
    Γ ⊢[PRAAx] factorsBounded listBody m Y (U*unit t+K*V) (V*unit t) := by
  unfold factorsBounded
  ipra_enter [hi] with [hh,hb,hr,hs,hv,pay] using [subst_price,subst_sign,subst_unit]
  ipra_scope i sh Δ shifting [T,h,b,N,k,m,r,L,M,U,V,t]
  have row := rows.allOpen.wk.impE hi
  let u := entry T' i
  let B := stackedRows (fstT u) (fstT (sndT u)) h' b' N' k'
  let C := stackedRows (fstT u) (sndT (sndT u)) h' b' N' k'
  exact estimate _ (TerminalCrossProduct.term T' h' b' N' k' i) U' V' _ (unit t') hv
    (unit_positive t') (near.allOpen.wk.impE hi)
    (paired (one : PTm 2) B C (b'*h') k' r' zero L' M' U' V'
      (Common.one_le_mul _ _ hb hh) hr hs hv row.andE₁ row.andE₂ pay)

#print axioms factors

end TerminalGramObservations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
