import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftHeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTransfer

/-! # Transfer a signed height using a compressed operator

The comparison frame, integral operator, lattice and scalar may all
depend on the prime. Only primes below the cutoff require these data.
The real estimate and the denominator cutoff use the same fixed
reference compression.
-/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.TerminalGainWeight (column upperBounds)
open GRH.TerminalDeterminantProduct (primeMajorant)
open Primes (prime)
open Products (fact)
open RationalArithmetic (multiply)
open RationalDivision (divide subst_divide positive)
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalLocalClearing (restrictionCost subst_restrictionCost)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLogarithmRate (under)
open RationalMatrixAlgebra (integralRect matEq matMul subst_integralRect subst_matEq subst_matMul)
open RationalMatrixTraceAndProjectors (metricGram metricProjector subst_metricGram subst_metricProjector)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)
open SignedPrimeHeight (Scale bound combine allowance upper_of_cover transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U b k W N x S r : PTm n} {R : ZB}

def imageTest (p H V U b k W S H' V' U' b' F X d ρ : PTm n) (g cap : ZT n) :=
  let β := restrictionCost p (metricProjector H' V' b' k) F b' b' d
  nonzero (determinant (metricGram H' V' b' k) k) ⋏ nonzero ρ ⋏
    matEq (pairing H' V' U' b' k) (scaleMat ρ (pairing H V U b k) k k) k k ⋏
    fullColumns F b' d ⋏ integralRect p U' b' b' ⋏
    matEq (matMul F X b' d k) (matMul U' V' b' b' k) b' k ⋏
    zle (value p (gramRatio H V b H' V' b' k)) (-g) ⋏
    zle (ZT.ofNat S*(ZT.ofNat β-ZT.ofNat k*value p (divide W ρ)-g)) cap

ipra_subst imageTest [subst_restrictionCost,subst_metricProjector,subst_nonzero,subst_determinant,
  subst_metricGram,subst_matEq,subst_scaleMat,subst_pairing,subst_fullColumns,subst_integralRect,
  subst_matMul,subst_value,subst_gramRatio,subst_divide,ZT.subst_mul,ZT.subst_sub,ZT.subst_neg,
  ZT.subst_ofNat]

theorem upper_of_image {H' V' U' b' F X d ρ : PTm (n+1)} {g : ZT (n+1)}
    (hg : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V b k) k))
    (ha : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U b k) k))
    (hw : Γ ⊢[PRAAx] nonzero W)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (multiplier H V U b k W)) N)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      imageTest (var 0) (Syn.shift H) (Syn.shift V) (Syn.shift U) (Syn.shift b) (Syn.shift k)
        (Syn.shift W) (Syn.shift S) H' V' U' b' F X d ρ g
        (ZT.ofNat (Syn.shift r)*R.val (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] upperBounds R N x (multiplier H V U b k W) S r := by
  apply upper_of_cover cover
  ipra_enter [hi,hp] with [hg,ha,hw] using [subst_multiplier,subst_nonzero,subst_determinant,
    subst_metricGram,subst_pairing]
  have h := (rows.allOpen.wk.wk.impE hi).impE hp
  unfold imageTest at h
  ipra_rcases h as ⟨hg',hr,e,hf,hu,image,gain,cost⟩
  exact signed_cap_of_image hp hg hg' hr e ha hw hf hu image gain cost

variable {Δ : List (Fm PTm 1)}

theorem transfer_of_energy (s : Scale) {M L m E H V U b k W x : PTm 1} {A B R : ZB}
    {a t u J : ZT 1} (w : s.w = column M L) (f : s.F = fact L)
    (hd : Δ ⊢[PRAAx] le one s.K) (hm : Δ ⊢[PRAAx] le one M) (hl : Δ ⊢[PRAAx] le (M*s.N) L)
    (hs : Δ ⊢[PRAAx] symmetric H b) (hp : Δ ⊢[PRAAx] positivePivots H b)
    (hg : Δ ⊢[PRAAx] nonzero (determinant (metricGram H V b k) k))
    (ha : Δ ⊢[PRAAx] nonzero (determinant (pairing H V U b k) k))
    (hx : Δ ⊢[PRAAx] positive x)
    (energy : Δ ⊢[PRAAx] loewnerLe (metricGram H (matMul U V b b k) b k)
      (scaleMat (multiply x x) (metricGram H V b k) k k) k)
    (small : Δ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) s.K t)
    (scalar : Δ ⊢[PRAAx] under (zabs (numeratorOf W)) (denominatorOf W) s.K u)
    (places : Δ ⊢[PRAAx] upperBounds R s.N (var 0) (multiplier H V U b k W) s.c m)
    (pay : Δ ⊢[PRAAx] allowance s R m M E)
    (localBound : Δ ⊢[PRAAx] primeMajorant (combine A R m) B s.N)
    (price : Δ ⊢[PRAAx] bound s (a+ZT.ofNat k*(t+u)) B J) :
    Δ ⊢[PRAAx] bound s a A (J+ZT.ofNat E) :=
  transfer w f hd hm hl (under_multiplier_of_energy hd hs hp hg ha hx energy small scalar)
    places pay localBound price

#print axioms upper_of_image
#print axioms transfer_of_energy

end LeanProofs.IPRA.Analysis.RationalLiftCompression
